/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MYZ25PointerChasingProtocolCore
import PNP.CommunicationComplexityClassesCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gadgetless Communication Lower Bounds for Pointer Chasing (`Claim 13`–`Corollary 3`, `MYZ '25`)

This module completes the core gadgetless pointer-chasing lower bound of Xinyu Mao, Guangxu Yang,
and Jiapeng Zhang (*Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer
Chasing*, *16th ITCS*, LIPIcs Vol. 325, pp. 75:1–75:14, 2025,
`https://doi.org/10.4230/LIPIcs.ITCS.2025.75`):

1. **Single-Leaf Accuracy (`Claim 13`, `n = 2 ∨ 4 ≤ n` Guard, & `n = 3` Counterexample):**
   - Proves `myz25_claim13_general` on every non-bad leaf `(L, out)` of `runDS` for `n ≥ 2, k ≥ 2`
     with explicit round-`k` parity dispatch (`k % 2`: Alice `aliveA` for odd `k`, Bob `aliveB`
     for even `k`).
   - Proves `myz25_claim13_leaf_accuracy`: for `n = 2 ∨ 4 ≤ n`, every good leaf has accuracy at
     most `81 / 125 < 2 / 3`, tightened to `27 / 50 = 0.54` when `n` is even or `n = 2`.
   - Constructs `witnessN3_26 ⊆ [3]^3` (`26` elements) and proves
     `myz25_p2_catch3_n3_claim13_refutation`: at `n = 3`, a `MYZDense` set achieves parity density
     `18 / 26 > 2 / 3` (matching `27 / 25 * (2 / 3) = 18 / 25 > 2 / 3`).
2. **Bad-Leaf Probability & Global Accuracy (`Claim 14`, `Lemma 12`):**
   - Proves `myz25_claim14_bad_prob`: summing bad leaf weights across `(k - 1)` rounds gives
     `dsBadLeafWeight ≤ (27 / 25) / n * (k - 1) * dsLeafFixedWeightSum`.
   - Deduces `myz25_lemma12_accuracy_vs_fixed` bounding global uniform accuracy against `PC_k`
     by `((n + 1) / 2) / n * (27 / 25) * n^(2n) + (27 / 25) / n * (k - 1) * dsLeafFixedWeightSum`.
3. **Average Fixed-Coordinate Potential (`Lemma 15`):**
   - Defines `dsDeficiency` and `dsPotential st := fixedA + fixedB + 10 * dsDeficiency`, proving
     `0 ≤ dsDeficiency st` via `card_xFixed_le` and `dsLeafFixedWeightSum ≤ 35 * CC * n^(2n)`
     (`myz25_lemma15_avg_fixed_le`) using `1 + 1 + 3/2 = 7/2` deficiency bits (`× 10 = 35`) per bit
     of communication.
4. **Distributional & Public-Coin Randomized Lower Bounds (`Theorem 2`, Padding, & `Corollary 3`):**
   - Proves `myz25_thm2_uniform_distributional_lb_exact`: any exact `(k - 1)`-round deterministic
     protocol solving `PC_k` with uniform accuracy `≥ 2/3` on `n = 2 ∨ 4 ≤ n` requires
     `n / (2025 * (k - 1)) ≤ CC` and `(k - 1) ≤ CC`, hence
     `n / (4050 * (k - 1)) + (k - 1) / 2 ≤ CC` (tightened to `19 / 5670 > 1 / 300` when `n` is even
     or `n = 2`).
   - Proves `myz25_thm2_uniform_distributional_lb_at_most` for `(≤ k - 1)`-round protocols via
     `padToExactRounds` (`n / (2025 * (k - 1)) ≤ CC + (k - 1)`).
   - Proves `myz25_cor3_randomized_pc_lb` and `myz25_cor3_randomized_pc_lb_weighted` via Yao
     minimax averaging for both `PubRandProtocol` (`HasBPPCost`) and general finite mixtures.

## References

- Xinyu Mao, Guangxu Yang, and Jiapeng Zhang (2025), *Gadgetless Lifting Beats Round Elimination:
  Improved Lower Bounds for Pointer Chasing*, *16th ITCS*, LIPIcs Vol. 325, pp. 75:1–75:14,
  `https://doi.org/10.4230/LIPIcs.ITCS.2025.75`.
- Noam Nisan and Avi Wigderson (1991), *Rounds in communication complexity revisited*, *23rd ACM STOC*,
  pp. 419–429, `doi:10.1145/103418.103463`.
- Amir Yehudayoff (2020), *Pointer chasing via triangular discrimination*, *Combinatorics, Probability
  and Computing* 29(4):485–494, `doi:10.1017/S0963548320000085`.
-/

set_option autoImplicit false

namespace PNP.MYZ25GadgetlessLiftingTheorem

open scoped BigOperators
open PNP.TreeCPDensityCore
open PNP.DeterministicQueryLiftingCore
open PNP.MNSW98AsymmetricCommCore (Turn)
open PNP.CommunicationComplexityClassesCore
open PNP.MYZ25DensityRestoringCore
open PNP.MYZ25PointerChasingProtocolCore

/-! ## Section 1: `Claim 13` (Single-Leaf Accuracy) & `n = 3` Counterexample -/

private theorem mul_le_mul_of_pow10_le {a b c : Nat}
    (hpow : (a * b) ^ 10 ≤ c ^ 10 * 2) :
    (a : ℝ) * (b : ℝ) ≤ (27 / 25 : ℝ) * (c : ℝ) := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [Nat.zero_pow (by decide : 0 < 10), Nat.zero_mul, Nat.le_zero] at hpow
    have hab : a * b = 0 := by
      by_contra hne
      have hpos := Nat.pow_pos (Nat.pos_of_ne_zero hne) (n := 10)
      omega
    have hab_r : (a : ℝ) * (b : ℝ) = 0 := by exact_mod_cast hab
    rw [hab_r]
    simp
  · have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
    by_contra hlt
    have hgt : (27 / 25 : ℝ) * (c : ℝ) < (a : ℝ) * (b : ℝ) := lt_of_not_ge hlt
    have hpow_lt : ((27 / 25 : ℝ) * (c : ℝ)) ^ 10 < ((a : ℝ) * (b : ℝ)) ^ 10 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide : 10 ≠ 0)
    have hreal : ((a : ℝ) * (b : ℝ)) ^ 10 ≤ (c : ℝ) ^ 10 * 2 := by exact_mod_cast hpow
    have h2 : (2 : ℝ) < ((27 : ℝ) / 25) ^ 10 := myz25_e1_constants.1
    have hc10_pos : 0 < (c : ℝ) ^ 10 := pow_pos hc_pos 10
    have hmul2 : (c : ℝ) ^ 10 * 2 < ((27 / 25 : ℝ) * (c : ℝ)) ^ 10 := by
      rw [mul_pow]
      nlinarith
    linarith

private theorem rectCount_const_X {n : Nat} (q : XDom n n → Bool) (X Y : List (XDom n n)) :
    rectCount (fun x _ => q x) X Y = (X.filter q).length * Y.length := by
  induction X with
  | nil => simp [rectCount]
  | cons x xs ih =>
      simp only [rectCount, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
      cases q x
      · simp [ih]
      · simp [List.length_cons, Nat.add_mul]; omega

private theorem rectCount_const_Y {n : Nat} (q : XDom n n → Bool) (X Y : List (XDom n n)) :
    rectCount (fun _ y => q y) X Y = X.length * (Y.filter q).length := by
  have heta : Y.filter (fun y => q y) = Y.filter q := rfl
  induction X with
  | nil => simp [rectCount]
  | cons x xs ih =>
      simp only [rectCount, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
        Nat.one_mul] at ih ⊢
      rw [heta] at ih ⊢
      rw [ih, Nat.add_comm]

private theorem rectCount_congr_mem {n : Nat} {P Q : XDom n n → XDom n n → Bool}
    {X Y : List (XDom n n)} (h : ∀ x ∈ X, ∀ y ∈ Y, P x y = Q x y) :
    rectCount P X Y = rectCount Q X Y := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
      simp only [rectCount, List.map_cons, List.sum_cons]
      have hx : (Y.filter (P x)).length = (Y.filter (Q x)).length := by
        congr 1
        exact List.filter_congr fun y hy => h x List.mem_cons_self y hy
      have hxs := ih fun x' hx' y hy => h x' (List.mem_cons_of_mem x hx') y hy
      dsimp only [rectCount] at hxs
      omega

private theorem rectCount_le_prod_length {n : Nat} (P : XDom n n → XDom n n → Bool)
    (X Y : List (XDom n n)) :
    rectCount P X Y ≤ X.length * Y.length := by
  induction X with
  | nil => simp [rectCount]
  | cons x xs ih =>
      simp only [rectCount, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
        Nat.one_mul] at ih ⊢
      have hlen : (Y.filter (P x)).length ≤ Y.length := List.length_filter_le _ _
      omega

private theorem myzDense_parity_count_le_real {N n : Nat} (hn : 0 < n)
    {A : List (XDom N n)} {J : List (Fin N)} (hD : MYZDense A J)
    {v : Fin N} (hv : v ∈ J) (b : Bool) :
    ((A.filter fun x => decide ((x v).val % 2 = 1) == b).length : ℝ) ≤
      (((n + 1) / 2 : Nat) : ℝ) / (n : ℝ) * (27 / 25 : ℝ) * (A.length : ℝ) := by
  have hpow := myzDense_parity_filter_pow10_le hD hv b
  have hlen := parityFinList_length_le n b
  have hpow' : ((A.filter fun x => decide ((x v).val % 2 = 1) == b).length * n) ^ 10 ≤
      (((n + 1) / 2) * A.length) ^ 10 * 2 := by
    rw [Nat.mul_pow] at hpow ⊢
    calc (A.filter fun x => decide ((x v).val % 2 = 1) == b).length ^ 10 * n ^ 10
        ≤ (parityFinList n b).length ^ 10 * A.length ^ 10 * 2 := hpow
      _ ≤ ((n + 1) / 2) ^ 10 * A.length ^ 10 * 2 :=
          Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlen 10))
      _ = (((n + 1) / 2) * A.length) ^ 10 * 2 := by rw [← Nat.mul_pow]
  have hmul := mul_le_mul_of_pow10_le hpow'
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Nat.cast_mul] at hmul
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hnpos]
  linarith

/-- **Claim 13 (General Parity-Density Accuracy Bound on Good Leaves):**
For `n ≥ 2`, `k ≥ 2`, and every non-bad leaf `(L, out)` satisfying `DSLeafInv hn k π L out`,
the number of pairs `(x, y) ∈ L.X × L.Y` where `π.eval x y = pcFn hn k x y` is at most
`((n + 1) / 2 : ℕ) / n * (27 / 25) * (|L.X| * |L.Y|)`. Dispatches explicitly on `k % 2`. -/
theorem myz25_claim13_general {n k : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) {L : DSState n} {out : Bool}
    (hinv : DSLeafInv hn k π L out) (hbad : L.bad = false) :
    (rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y)) L.X L.Y : ℝ) ≤
      (((n + 1) / 2 : Nat) : ℝ) / (n : ℝ) * (27 / 25 : ℝ) *
        ((L.X.length * L.Y.length : Nat) : ℝ) := by
  obtain ⟨heval, _, _, _, _, hXd, hYd, _, _, _, _, _, _, _, _, _, hptr, hpar⟩ := hinv
  have hzal := hpar hbad
  by_cases hkodd : k % 2 = 1
  · simp only [hkodd, ↓reduceIte] at hzal
    have hke : (k - 1) % 2 = 0 := by omega
    have hk_eq : k = (k - 1) + 1 := by omega
    have hcongr : rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y)) L.X L.Y =
        rectCount (fun x _ => decide ((x L.z).val % 2 = 1) == out) L.X L.Y := by
      refine rectCount_congr_mem fun x hx y hy => ?_
      rw [heval x hx y hy, pcFn_eq_decide]
      have hpc : pcPtr ⟨0, by omega⟩ k x y = x L.z := by
        conv_lhs => rw [hk_eq]
        rw [pcPtr_succ_even _ hke, hptr x hx y hy]
      rw [hpc]
      cases out <;> cases decide ((x L.z).val % 2 = 1) <;> rfl
    rw [hcongr, rectCount_const_X, Nat.cast_mul, Nat.cast_mul]
    have hcnt := myzDense_parity_count_le_real (by omega : 0 < n) hXd hzal out
    have hY0 : (0 : ℝ) ≤ L.Y.length := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hcnt hY0
    linarith
  · simp only [hkodd, ↓reduceIte] at hzal
    have hko : (k - 1) % 2 = 1 := by omega
    have hk_eq : k = (k - 1) + 1 := by omega
    have hcongr : rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y)) L.X L.Y =
        rectCount (fun _ y => decide ((y L.z).val % 2 = 1) == out) L.X L.Y := by
      refine rectCount_congr_mem fun x hx y hy => ?_
      rw [heval x hx y hy, pcFn_eq_decide]
      have hpc : pcPtr ⟨0, by omega⟩ k x y = y L.z := by
        conv_lhs => rw [hk_eq]
        rw [pcPtr_succ_odd _ hko, hptr x hx y hy]
      rw [hpc]
      cases out <;> cases decide ((y L.z).val % 2 = 1) <;> rfl
    rw [hcongr, rectCount_const_Y, Nat.cast_mul, Nat.cast_mul]
    have hcnt := myzDense_parity_count_le_real (by omega : 0 < n) hYd hzal out
    have hX0 : (0 : ℝ) ≤ L.X.length := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hcnt hX0
    linarith

/-- **Claim 13 (`n = 2 ∨ 4 ≤ n` Leaf Accuracy Ceiling):**
For `n = 2 ∨ 4 ≤ n` and `k ≥ 2`, every good leaf `(L, out)` has accuracy at most `81 / 125 < 2 / 3`
(tightened to `27 / 50` whenever `n` is even or `n = 2`). -/
theorem myz25_claim13_leaf_accuracy {n k : Nat} (hn : n = 2 ∨ 4 ≤ n) (hk : 2 ≤ k)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) {L : DSState n} {out : Bool}
    (hinv : DSLeafInv (by rcases hn with rfl | h <;> omega) k π L out) (hbad : L.bad = false) :
    (rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y)) L.X L.Y : ℝ) ≤
        (81 / 125 : ℝ) * ((L.X.length * L.Y.length : Nat) : ℝ) ∧
      ((n % 2 = 0 ∨ n = 2) →
        (rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y)) L.X L.Y : ℝ) ≤
          (27 / 50 : ℝ) * ((L.X.length * L.Y.length : Nat) : ℝ)) := by
  have hn2 : 2 ≤ n := by rcases hn with rfl | h <;> omega
  have hgen := myz25_claim13_general hn2 hk π hinv hbad
  have hm := myz25_parity_margin_le hn
  have hW0 : (0 : ℝ) ≤ ((L.X.length * L.Y.length : Nat) : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, fun hev => ?_⟩
  · exact le_trans hgen (mul_le_mul_of_nonneg_right hm.1 hW0)
  · exact le_trans hgen (mul_le_mul_of_nonneg_right (hm.2 hev) hW0)

/-- Explicit `26`-element subset of `[3]^3` omitting `(1, 2, 2)`, refuting `Claim 13`'s `≤ 2 / 3`
leaf accuracy bound at `n = 3`. -/
def witnessN3_26 : List (XDom 3 3) :=
  (allXDom 3 3).filter fun x =>
    !(decide ((x ⟨0, by decide⟩).val = 1 ∧ (x ⟨1, by decide⟩).val = 2 ∧
      (x ⟨2, by decide⟩).val = 2))

/-- **Domain-Guard Refutation (`n = 3`):**
At `n = 3`:
1. the `Claim 13` factor `((3 + 1) / 2) / 3 * (27 / 25)` equals `18 / 25 > 2 / 3`;
2. `witnessN3_26 ⊆ [3]^3` is `Nodup`, has size `26`, is `MYZDense` on `Fin 3`, and satisfies
   `2 * |witnessN3_26| < 3 * |{x ∈ witnessN3_26 : (x 0) mod 2 = 0}|` (`18 / 26 > 2 / 3`), so the
   constant `false` predictor achieves accuracy `18 / 26 > 2 / 3` on `witnessN3_26 × [3]^3`
   against `pcFn _ 1`. -/
theorem myz25_p2_catch3_n3_claim13_refutation :
    ((2 : ℝ) / 3 < (((3 + 1) / 2 : Nat) : ℝ) / (3 : ℝ) * (27 / 25 : ℝ)) ∧
    witnessN3_26.Nodup ∧
    witnessN3_26.length = 26 ∧
    MYZDense witnessN3_26 (List.finRange 3) ∧
    2 * witnessN3_26.length <
      3 * (witnessN3_26.filter fun x => decide ((x ⟨0, by decide⟩).val % 2 = 0)).length ∧
    2 * (witnessN3_26.length * (allXDom 3 3).length) <
      3 * rectCount (fun x y => decide (false == pcFn (by decide : 0 < 3) 1 x y))
        witnessN3_26 (allXDom 3 3) := by
  have hdense : MYZDense witnessN3_26 (List.finRange 3) := by
    have hnone : findMaxViolationMYZ witnessN3_26 (List.finRange 3) = none := by decide
    have hfm := findMaxViolationMYZ_spec witnessN3_26 (List.finRange 3) (List.nodup_finRange 3)
    rwa [hnone] at hfm
  refine ⟨by norm_num, (allXDom_nodup 3 3).filter _, by decide, hdense, by decide, by decide⟩

/-! ## Section 2: Bad-Leaf Probability (`Claim 14`) & Global Accuracy (`Lemma 12`) -/

private theorem sum_map_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons] <;> omega

private theorem sum_map_le_of_le_real {α : Type} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := h a List.mem_cons_self
      have has := ih fun x hx => h x (List.mem_cons_of_mem a hx)
      linarith

private theorem sum_map_const_mul_real {α : Type} (l : List α) (c : ℝ) (w : α → ℝ) :
    (l.map fun x => c * w x).sum = c * (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem sum_map_nat_cast {α : Type} (l : List α) (f : α → Nat) :
    ((l.map f).sum : ℝ) = (l.map fun x => (f x : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

private theorem sum_filter_le_all_real {α : Type} (l : List α) (p : α → Bool) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      have ha0 := hf a List.mem_cons_self
      have ih' := ih fun x hx => hf x (List.mem_cons_of_mem a hx)
      cases p a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]
        linarith

private theorem sum_filter_not_alive_cov {n : Nat} (aliveB fixedB : List (Fin n))
    (hcomp : ∀ v : Fin n, v ∈ aliveB ↔ v ∉ fixedB) (z : Fin n) :
    ∀ (A : List (XDom n n)),
      (A.filter fun x => decide (x z ∉ aliveB)).length ≤
        (fixedB.map fun v => (A.filter fun x => x z == v).length).sum
  | [] => Nat.zero_le _
  | a :: as => by
      have ih := sum_filter_not_alive_cov aliveB fixedB hcomp z as
      by_cases ha : decide (a z ∉ aliveB) = true
      · have hnot : a z ∉ aliveB := of_decide_eq_true ha
        have hmem_fix : a z ∈ fixedB :=
          Classical.byContradiction fun hnf => hnot ((hcomp (a z)).mpr hnf)
        have step : ∀ (L : List (Fin n)), a z ∈ L →
            (L.map fun v => (as.filter fun x => x z == v).length).sum + 1 ≤
              (L.map fun v => ((a :: as).filter fun x => x z == v).length).sum := by
          intro L hL
          induction L with
          | nil => cases hL
          | cons v vs ihv =>
              have hsub : (vs.map fun u => (as.filter fun x => x z == u).length).sum ≤
                  (vs.map fun u => ((a :: as).filter fun x => x z == u).length).sum := by
                clear ihv hL
                induction vs with
                | nil => exact Nat.le_refl 0
                | cons u us ihu =>
                    have hle' : (as.filter fun x => x z == u).length ≤
                        ((a :: as).filter fun x => x z == u).length := by
                      rw [List.filter_cons]; cases a z == u <;> simp
                    simp only [List.map_cons, List.sum_cons]
                    omega
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hL with rfl | hrest
              · have heq : ((a :: as).filter fun x => x z == a z).length =
                    (as.filter fun x => x z == a z).length + 1 := by
                  rw [List.filter_cons, beq_self_eq_true]; rfl
                omega
              · have hle_v : (as.filter fun x => x z == v).length ≤
                    ((a :: as).filter fun x => x z == v).length := by
                  rw [List.filter_cons]; cases a z == v <;> simp
                have ihv' := ihv hrest
                omega
        have hstep := step fixedB hmem_fix
        have ha_len : ((a :: as).filter fun x => decide (x z ∉ aliveB)).length =
            (as.filter fun x => decide (x z ∉ aliveB)).length + 1 := by
          rw [List.filter_cons, ha]; rfl
        rw [ha_len]
        omega
      · have haf : decide (a z ∉ aliveB) = false := Bool.eq_false_iff.mpr ha
        have hsub : (fixedB.map fun v => (as.filter fun x => x z == v).length).sum ≤
            (fixedB.map fun v => ((a :: as).filter fun x => x z == v).length).sum := by
          clear ih hcomp
          induction fixedB with
          | nil => exact Nat.le_refl 0
          | cons v vs ihv =>
              have hle_v : (as.filter fun x => x z == v).length ≤
                  ((a :: as).filter fun x => x z == v).length := by
                rw [List.filter_cons]; cases a z == v <;> simp
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add hle_v ihv
        have ha_len : ((a :: as).filter fun x => decide (x z ∉ aliveB)).length =
            (as.filter fun x => decide (x z ∉ aliveB)).length := by
          rw [List.filter_cons, haf]; rfl
        rw [ha_len]
        omega

private theorem myzDense_filter_not_alive_le_real {n : Nat} (hn : 2 ≤ n)
    (A : List (XDom n n)) (aliveA aliveB fixedB : List (Fin n)) (z : Fin n)
    (hD : MYZDense A aliveA) (hz : z ∈ aliveA)
    (hcompB : ∀ v : Fin n, v ∈ aliveB ↔ v ∉ fixedB) :
    ((A.filter fun x => decide (x z ∉ aliveB)).length : ℝ) ≤
      (fixedB.length : ℝ) * ((27 / 25 : ℝ) / (n : ℝ)) * (A.length : ℝ) := by
  have hcov := sum_filter_not_alive_cov aliveB fixedB hcompB z A
  have hcov_r : ((A.filter fun x => decide (x z ∉ aliveB)).length : ℝ) ≤
      (fixedB.map fun v => ((A.filter fun x => x z == v).length : ℝ)).sum := by
    have hr : ((A.filter fun x => decide (x z ∉ aliveB)).length : ℝ) ≤
        ((fixedB.map fun v => (A.filter fun x => x z == v).length).sum : ℝ) := by
      exact_mod_cast hcov
    rwa [sum_map_nat_cast] at hr
  have hterm : ∀ v ∈ fixedB,
      ((A.filter fun x => x z == v).length : ℝ) ≤ ((27 / 25 : ℝ) / (n : ℝ)) * (A.length : ℝ) := by
    intro v _
    let β : XDom n n := fun _ => v
    have hfilt : A.filter (xAgree [z] β) = A.filter fun x => x z == v := by
      congr 1; funext x; simp [xAgree, β]
    have hden := hD [z] (by simp) (by simp)
      (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact hz) β
    simp only [List.length_singleton, Nat.pow_one, hfilt] at hden
    have hmul := mul_le_mul_of_pow10_le hden
    have hnpos : (0 : ℝ) < n := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hnpos]
    linarith
  have hsum := sum_map_le_of_le_real fixedB
    (fun v => ((A.filter fun x => x z == v).length : ℝ))
    (fun _ => ((27 / 25 : ℝ) / (n : ℝ)) * (A.length : ℝ)) hterm
  have hconst : (fixedB.map fun _ => ((27 / 25 : ℝ) / (n : ℝ)) * (A.length : ℝ)).sum =
      (fixedB.length : ℝ) * ((27 / 25 : ℝ) / (n : ℝ)) * (A.length : ℝ) := by
    clear hcompB hcov hcov_r hterm hsum
    induction fixedB with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one, ih]; ring
  linarith

private theorem st_fixed_mul_weight_le_dsLeafFixedWeightSum {n : Nat} (st : DSState n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool)
    (hXnd : st.X.Nodup) (hYnd : st.Y.Nodup)
    (hAnd : st.aliveA.Nodup) (hBnd : st.aliveB.Nodup) :
    ((st.fixedA.length + st.fixedB.length : Nat) : ℝ) *
        ((st.X.length : ℝ) * (st.Y.length : ℝ)) ≤
      (dsLeafFixedWeightSum st π : ℝ) := by
  have hmono := dsBuild_leaves_mono π st hXnd hYnd hAnd hBnd
  have hsum := dsBuild_weight_sum st π hXnd hYnd hAnd hBnd
  have hsum_r : ((dsBuild st π).leaves.map
      fun lo => ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ)).sum =
      (st.X.length : ℝ) * (st.Y.length : ℝ) := by
    rw [← sum_map_nat_cast, hsum, Nat.cast_mul]
  have hle := sum_map_le_of_le_real (dsBuild st π).leaves
    (fun lo => ((st.fixedA.length + st.fixedB.length : Nat) : ℝ) *
      ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ))
    (fun lo => ((lo.1.fixedA.length + lo.1.fixedB.length : Nat) : ℝ) *
      ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ))
    fun lo hlo => by
      have hm := hmono lo hlo
      have hfix_r : ((st.fixedA.length + st.fixedB.length : Nat) : ℝ) ≤
          ((lo.1.fixedA.length + lo.1.fixedB.length : Nat) : ℝ) := by
        exact_mod_cast Nat.add_le_add hm.2.2.1 hm.2.2.2.1
      exact mul_le_mul_of_nonneg_right hfix_r (Nat.cast_nonneg _)
  rw [sum_map_const_mul_real, hsum_r] at hle
  have hfix_r : (dsLeafFixedWeightSum st π : ℝ) = ((dsBuild st π).leaves.map fun lo =>
      ((lo.1.fixedA.length + lo.1.fixedB.length : Nat) : ℝ) *
        ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ)).sum := by
    dsimp only [dsLeafFixedWeightSum]
    rw [sum_map_nat_cast]
    congr 1
    apply List.map_congr_left
    intro lo _
    rw [Nat.cast_mul]
  linarith

private theorem claim14_bad_aux {n : Nat} (hn : 2 ≤ n) (k : Nat) :
    ∀ (s : Nat) (turn : Turn) (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (st : DSState n),
      DSStateInv hn st →
      st.bad = false →
      (match turn, π with
       | .alice, .alice _ _ _ =>
           st.r % 2 = 1 ∧ st.r + s + 1 = k ∧ ExactCont .alice s π ∧ st.z ∈ st.aliveA
       | .bob, .bob _ _ _ =>
           st.r % 2 = 0 ∧ st.r + s + 1 = k ∧ ExactCont .bob s π ∧ st.z ∈ st.aliveB
       | _, _ => False) →
      (dsBadLeafWeight st π : ℝ) ≤
        (27 / 25 : ℝ) / (n : ℝ) * ((s + 1 : Nat) : ℝ) * (dsLeafFixedWeightSum st π : ℝ)
  | _, .alice, .leaf _, _, _, _, h => False.elim h
  | _, .alice, .bob _ _ _, _, _, _, h => False.elim h
  | _, .bob, .leaf _, _, _, _, h => False.elim h
  | _, .bob, .alice _ _ _, _, _, _, h => False.elim h
  | s, .alice, .alice part l r, st, hinv, hbadF, ⟨hodd, hreq, hex, hzal⟩ => by
      have hexits_bad := dsBadLeafWeight_eq_sum_exitsAlice st (.alice part l r)
      have hexits_fix := dsLeafFixedWeightSum_eq_sum_exitsAlice st (.alice part l r)
      have hbad_sum := dsRoundExitsAlice_bad_sum hn (.alice part l r) st hinv hbadF hodd trivial
      have hinvs := dsRoundExitsAlice_invs hn k (.alice part l r) s st hinv ⟨hodd, hreq, hex⟩
      let exits := dsRoundExitsAlice st (.alice part l r)
      have hsplit : ((exits.map fun q => dsBadLeafWeight q.1 q.2).sum : ℝ) =
          ((exits.filter fun q => q.1.bad).map fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum +
            ((exits.filter fun q => !q.1.bad).map
              fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum := by
        have hs := sum_map_filter_split exits (fun q => q.1.bad) (fun q => dsBadLeafWeight q.1 q.2)
        have hsr : ((exits.map fun q => dsBadLeafWeight q.1 q.2).sum : ℝ) =
            (((exits.filter fun q => q.1.bad).map fun q => dsBadLeafWeight q.1 q.2).sum : ℝ) +
              (((exits.filter fun q => !q.1.bad).map
                fun q => dsBadLeafWeight q.1 q.2).sum : ℝ) := by exact_mod_cast hs
        rw [sum_map_nat_cast] at hsr ⊢
        rw [sum_map_nat_cast, sum_map_nat_cast] at hsr
        exact hsr
      have hbad_part :
          ((exits.filter fun q => q.1.bad).map fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum ≤
            (27 / 25 : ℝ) / (n : ℝ) * (dsLeafFixedWeightSum st (.alice part l r) : ℝ) := by
        have hcongr : (exits.filter fun q => q.1.bad).map (fun q => dsBadLeafWeight q.1 q.2) =
            (exits.filter fun q => q.1.bad).map (fun q => q.1.X.length * q.1.Y.length) := by
          apply List.map_congr_left
          intro q hq
          obtain ⟨hqf, hqb⟩ := List.mem_filter.mp hq
          have hi := (hinvs q hqf).1
          exact dsBadLeafWeight_of_bad q.1 q.2 hi.X_nd hi.Y_nd hi.aliveA_nd hi.aliveB_nd hqb
        have hbad_r : ((exits.filter fun q => q.1.bad).map
            fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum =
            (((st.X.filter fun x => decide (x st.z ∉ st.aliveB)).length *
              st.Y.length : Nat) : ℝ) := by
          rw [← sum_map_nat_cast, hcongr]
          exact_mod_cast hbad_sum
        rw [hbad_r, Nat.cast_mul]
        have hfil := myzDense_filter_not_alive_le_real hn st.X st.aliveA st.aliveB st.fixedB st.z
          hinv.X_dense hzal hinv.compB
        have hY0 : (0 : ℝ) ≤ st.Y.length := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hfil hY0
        have hfix := st_fixed_mul_weight_le_dsLeafFixedWeightSum st (.alice part l r)
          hinv.X_nd hinv.Y_nd hinv.aliveA_nd hinv.aliveB_nd
        have hfixB_r : (st.fixedB.length : ℝ) * ((st.X.length : ℝ) * (st.Y.length : ℝ)) ≤
            (dsLeafFixedWeightSum st (.alice part l r) : ℝ) := by
          have hw0 : (0 : ℝ) ≤ (st.X.length : ℝ) * (st.Y.length : ℝ) := by positivity
          have hle_sum : (st.fixedB.length : ℝ) ≤
              ((st.fixedA.length + st.fixedB.length : Nat) : ℝ) := by
            exact_mod_cast Nat.le_add_left st.fixedB.length st.fixedA.length
          exact (mul_le_mul_of_nonneg_right hle_sum hw0).trans hfix
        have hcoeff0 : (0 : ℝ) ≤ (27 / 25 : ℝ) / (n : ℝ) := by positivity
        have hmul2 := mul_le_mul_of_nonneg_left hfixB_r hcoeff0
        linarith
      have hgood_part :
          ((exits.filter fun q => !q.1.bad).map fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum ≤
            (27 / 25 : ℝ) / (n : ℝ) * (s : ℝ) *
              (dsLeafFixedWeightSum st (.alice part l r) : ℝ) := by
        cases s with
        | zero =>
            have hall0 : (exits.filter fun q => !q.1.bad).map
                (fun q => (dsBadLeafWeight q.1 q.2 : ℝ)) =
                (exits.filter fun q => !q.1.bad).map (fun _ => (0 : ℝ)) := by
              apply List.map_congr_left
              intro q hq
              obtain ⟨hqf, hqb⟩ := List.mem_filter.mp hq
              have hqbF : q.1.bad = false := Bool.eq_false_iff.mpr (by simpa using hqb)
              have hqinv := (hinvs q hqf).2.2.2
              cases hq2 : q.2 with
              | leaf out => rw [dsBadLeafWeight_leaf_false q.1 out hqbF]; simp
              | bob _ _ _ => rw [hq2] at hqinv; obtain ⟨_, hcontra, _⟩ := hqinv; omega
              | alice _ _ _ => rw [hq2] at hqinv; cases hqinv
            have hsum0 : ((exits.filter fun q => !q.1.bad).map
                fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum = 0 := by
              rw [hall0]
              induction (exits.filter fun q => !q.1.bad) with
              | nil => rfl
              | cons _ _ ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
            rw [hsum0]
            simp
        | succ s' =>
            have hterm : ∀ q ∈ exits.filter (fun q => !q.1.bad),
                (dsBadLeafWeight q.1 q.2 : ℝ) ≤
                  (27 / 25 : ℝ) / (n : ℝ) * ((s' + 1 : Nat) : ℝ) *
                    (dsLeafFixedWeightSum q.1 q.2 : ℝ) := by
              intro q hq
              obtain ⟨hqf, hqb⟩ := List.mem_filter.mp hq
              have hqbF : q.1.bad = false := Bool.eq_false_iff.mpr (by simpa using hqb)
              obtain ⟨hqinv, _, hqzal, hqshape⟩ := hinvs q hqf
              cases hq2 : q.2 with
              | leaf out => rw [hq2] at hqshape; omega
              | alice _ _ _ => rw [hq2] at hqshape; cases hqshape
              | bob p2 l2 r2 =>
                  rw [hq2] at hqshape
                  obtain ⟨s'', hs'', hex'', hr'', hev''⟩ := hqshape
                  have hs_eq : s'' = s' := by omega
                  rw [hs_eq] at hex'' hr''
                  exact claim14_bad_aux hn k s' .bob (.bob p2 l2 r2) q.1 hqinv hqbF
                    ⟨hev'', hr'', hex'', hqzal hqbF⟩
            have hle1 := sum_map_le_of_le_real (exits.filter fun q => !q.1.bad)
              (fun q => (dsBadLeafWeight q.1 q.2 : ℝ))
              (fun q => (27 / 25 : ℝ) / (n : ℝ) * ((s' + 1 : Nat) : ℝ) *
                (dsLeafFixedWeightSum q.1 q.2 : ℝ))
              hterm
            rw [sum_map_const_mul_real] at hle1
            have hle2 := sum_filter_le_all_real exits (fun q => !q.1.bad)
              (fun q => (dsLeafFixedWeightSum q.1 q.2 : ℝ))
              (fun _ _ => Nat.cast_nonneg _)
            have hfix_r : (exits.map fun q => (dsLeafFixedWeightSum q.1 q.2 : ℝ)).sum =
                (dsLeafFixedWeightSum st (.alice part l r) : ℝ) := by
              rw [← sum_map_nat_cast, ← hexits_fix]
            have hcoeff0 : (0 : ℝ) ≤ (27 / 25 : ℝ) / (n : ℝ) * ((s' + 1 : Nat) : ℝ) := by
              positivity
            have hle3 := mul_le_mul_of_nonneg_left (hle2.trans_eq hfix_r) hcoeff0
            push_cast at hle1 hle3 ⊢
            linarith
      rw [hexits_bad, hsplit]
      push_cast
      linarith
  | s, .bob, .bob part l r, st, hinv, hbadF, ⟨heven, hreq, hex, hzal⟩ => by
      have hexits_bad := dsBadLeafWeight_eq_sum_exitsBob st (.bob part l r)
      have hexits_fix := dsLeafFixedWeightSum_eq_sum_exitsBob st (.bob part l r)
      have hbad_sum := dsRoundExitsBob_bad_sum hn (.bob part l r) st hinv hbadF heven trivial
      have hinvs := dsRoundExitsBob_invs hn k (.bob part l r) s st hinv ⟨heven, hreq, hex⟩
      let exits := dsRoundExitsBob st (.bob part l r)
      have hsplit : ((exits.map fun q => dsBadLeafWeight q.1 q.2).sum : ℝ) =
          ((exits.filter fun q => q.1.bad).map fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum +
            ((exits.filter fun q => !q.1.bad).map
              fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum := by
        have hs := sum_map_filter_split exits (fun q => q.1.bad) (fun q => dsBadLeafWeight q.1 q.2)
        have hsr : ((exits.map fun q => dsBadLeafWeight q.1 q.2).sum : ℝ) =
            (((exits.filter fun q => q.1.bad).map fun q => dsBadLeafWeight q.1 q.2).sum : ℝ) +
              (((exits.filter fun q => !q.1.bad).map
                fun q => dsBadLeafWeight q.1 q.2).sum : ℝ) := by exact_mod_cast hs
        rw [sum_map_nat_cast] at hsr ⊢
        rw [sum_map_nat_cast, sum_map_nat_cast] at hsr
        exact hsr
      have hbad_part :
          ((exits.filter fun q => q.1.bad).map fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum ≤
            (27 / 25 : ℝ) / (n : ℝ) * (dsLeafFixedWeightSum st (.bob part l r) : ℝ) := by
        have hcongr : (exits.filter fun q => q.1.bad).map (fun q => dsBadLeafWeight q.1 q.2) =
            (exits.filter fun q => q.1.bad).map (fun q => q.1.X.length * q.1.Y.length) := by
          apply List.map_congr_left
          intro q hq
          obtain ⟨hqf, hqb⟩ := List.mem_filter.mp hq
          have hi := (hinvs q hqf).1
          exact dsBadLeafWeight_of_bad q.1 q.2 hi.X_nd hi.Y_nd hi.aliveA_nd hi.aliveB_nd hqb
        have hbad_r : ((exits.filter fun q => q.1.bad).map
            fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum =
            ((st.X.length * (st.Y.filter fun y => decide (y st.z ∉ st.aliveA)).length : Nat) : ℝ) := by
          rw [← sum_map_nat_cast, hcongr]
          exact_mod_cast hbad_sum
        rw [hbad_r, Nat.cast_mul]
        have hfil := myzDense_filter_not_alive_le_real hn st.Y st.aliveB st.aliveA st.fixedA st.z
          hinv.Y_dense hzal hinv.compA
        have hX0 : (0 : ℝ) ≤ st.X.length := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hfil hX0
        have hfix := st_fixed_mul_weight_le_dsLeafFixedWeightSum st (.bob part l r)
          hinv.X_nd hinv.Y_nd hinv.aliveA_nd hinv.aliveB_nd
        have hfixA_r : (st.fixedA.length : ℝ) * ((st.X.length : ℝ) * (st.Y.length : ℝ)) ≤
            (dsLeafFixedWeightSum st (.bob part l r) : ℝ) := by
          have hw0 : (0 : ℝ) ≤ (st.X.length : ℝ) * (st.Y.length : ℝ) := by positivity
          have hle_sum : (st.fixedA.length : ℝ) ≤
              ((st.fixedA.length + st.fixedB.length : Nat) : ℝ) := by
            exact_mod_cast Nat.le_add_right st.fixedA.length st.fixedB.length
          exact (mul_le_mul_of_nonneg_right hle_sum hw0).trans hfix
        have hcoeff0 : (0 : ℝ) ≤ (27 / 25 : ℝ) / (n : ℝ) := by positivity
        have hmul2 := mul_le_mul_of_nonneg_left hfixA_r hcoeff0
        nlinarith
      have hgood_part :
          ((exits.filter fun q => !q.1.bad).map fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum ≤
            (27 / 25 : ℝ) / (n : ℝ) * (s : ℝ) *
              (dsLeafFixedWeightSum st (.bob part l r) : ℝ) := by
        cases s with
        | zero =>
            have hall0 : (exits.filter fun q => !q.1.bad).map
                (fun q => (dsBadLeafWeight q.1 q.2 : ℝ)) =
                (exits.filter fun q => !q.1.bad).map (fun _ => (0 : ℝ)) := by
              apply List.map_congr_left
              intro q hq
              obtain ⟨hqf, hqb⟩ := List.mem_filter.mp hq
              have hqbF : q.1.bad = false := Bool.eq_false_iff.mpr (by simpa using hqb)
              have hqinv := (hinvs q hqf).2.2.2
              cases hq2 : q.2 with
              | leaf out => rw [dsBadLeafWeight_leaf_false q.1 out hqbF]; simp
              | alice _ _ _ => rw [hq2] at hqinv; obtain ⟨_, hcontra, _⟩ := hqinv; omega
              | bob _ _ _ => rw [hq2] at hqinv; cases hqinv
            have hsum0 : ((exits.filter fun q => !q.1.bad).map
                fun q => (dsBadLeafWeight q.1 q.2 : ℝ)).sum = 0 := by
              rw [hall0]
              induction (exits.filter fun q => !q.1.bad) with
              | nil => rfl
              | cons _ _ ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
            rw [hsum0]
            simp
        | succ s' =>
            have hterm : ∀ q ∈ exits.filter (fun q => !q.1.bad),
                (dsBadLeafWeight q.1 q.2 : ℝ) ≤
                  (27 / 25 : ℝ) / (n : ℝ) * ((s' + 1 : Nat) : ℝ) *
                    (dsLeafFixedWeightSum q.1 q.2 : ℝ) := by
              intro q hq
              obtain ⟨hqf, hqb⟩ := List.mem_filter.mp hq
              have hqbF : q.1.bad = false := Bool.eq_false_iff.mpr (by simpa using hqb)
              obtain ⟨hqinv, _, hqzal, hqshape⟩ := hinvs q hqf
              cases hq2 : q.2 with
              | leaf out => rw [hq2] at hqshape; omega
              | bob _ _ _ => rw [hq2] at hqshape; cases hqshape
              | alice p2 l2 r2 =>
                  rw [hq2] at hqshape
                  obtain ⟨s'', hs'', hex'', hr'', hodd''⟩ := hqshape
                  have hs_eq : s'' = s' := by omega
                  rw [hs_eq] at hex'' hr''
                  exact claim14_bad_aux hn k s' .alice (.alice p2 l2 r2) q.1 hqinv hqbF
                    ⟨hodd'', hr'', hex'', hqzal hqbF⟩
            have hle1 := sum_map_le_of_le_real (exits.filter fun q => !q.1.bad)
              (fun q => (dsBadLeafWeight q.1 q.2 : ℝ))
              (fun q => (27 / 25 : ℝ) / (n : ℝ) * ((s' + 1 : Nat) : ℝ) *
                (dsLeafFixedWeightSum q.1 q.2 : ℝ))
              hterm
            rw [sum_map_const_mul_real] at hle1
            have hle2 := sum_filter_le_all_real exits (fun q => !q.1.bad)
              (fun q => (dsLeafFixedWeightSum q.1 q.2 : ℝ))
              (fun _ _ => Nat.cast_nonneg _)
            have hfix_r : (exits.map fun q => (dsLeafFixedWeightSum q.1 q.2 : ℝ)).sum =
                (dsLeafFixedWeightSum st (.bob part l r) : ℝ) := by
              rw [← sum_map_nat_cast, ← hexits_fix]
            have hcoeff0 : (0 : ℝ) ≤ (27 / 25 : ℝ) / (n : ℝ) * ((s' + 1 : Nat) : ℝ) := by
              positivity
            have hle3 := mul_le_mul_of_nonneg_left (hle2.trans_eq hfix_r) hcoeff0
            push_cast at hle1 hle3 ⊢
            linarith
      rw [hexits_bad, hsplit]
      push_cast
      linarith

/-- **Claim 14 (Total Bad-Leaf Weight Bound across `(k - 1)` Rounds):**
For `n ≥ 2`, `k ≥ 2`, and every exact `(k - 1)`-round deterministic protocol `π` starting at Alice,
`dsBadLeafWeight (dsInitState _) π ≤ (27 / 25) / n * (k - 1) * dsLeafFixedWeightSum (dsInitState _) π`. -/
theorem myz25_claim14_bad_prob {n k : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool)
    (hπ : HasExactRounds .alice (k - 1) π) :
    (dsBadLeafWeight (dsInitState (by omega)) π : ℝ) ≤
      (27 / 25 : ℝ) / (n : ℝ) * ((k - 1 : Nat) : ℝ) *
        (dsLeafFixedWeightSum (dsInitState (by omega)) π : ℝ) := by
  have hk_eq : k - 1 = (k - 2) + 1 := by omega
  rw [hk_eq] at hπ
  cases π with
  | leaf _ => cases hπ
  | bob _ _ _ => cases hπ
  | alice part l r =>
      dsimp only [HasExactRounds] at hπ
      have hex : ExactCont .alice (k - 2) (.alice part l r) := by
        cases hk2 : k - 2 with
        | zero => rw [hk2] at hπ; exact hπ
        | succ m => rw [hk2] at hπ; exact hπ
      have hres := claim14_bad_aux hn k (k - 2) .alice (.alice part l r)
        (@dsInitState n (by omega)) (dsInitState_inv hn) rfl
        ⟨rfl, by dsimp only [dsInitState]; omega, hex, by simp [dsInitState]⟩
      have hs1 : k - 2 + 1 = k - 1 := by omega
      rwa [hs1] at hres

/-- **Lemma 12 (Global Uniform Accuracy Bound vs. Fixed Coordinates):**
For `n ≥ 2`, `k ≥ 2`, and any exact `(k - 1)`-round protocol `π` starting at Alice, the number
of uniform inputs `(x, y) ∈ [n]^n × [n]^n` on which `π.eval x y = pcFn hn k x y` is at most
`((n + 1) / 2 : ℕ) / n * (27 / 25) * n ^ (2 * n) + (27 / 25) / n * (k - 1) * dsLeafFixedWeightSum`. -/
theorem myz25_lemma12_accuracy_vs_fixed {n k : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool)
    (hπ : HasExactRounds .alice (k - 1) π) :
    (rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y))
        (allXDom n n) (allXDom n n) : ℝ) ≤
      (((n + 1) / 2 : Nat) : ℝ) / (n : ℝ) * (27 / 25 : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) +
        (27 / 25 : ℝ) / (n : ℝ) * ((k - 1 : Nat) : ℝ) *
          (dsLeafFixedWeightSum (dsInitState (by omega)) π : ℝ) := by
  let P : XDom n n → XDom n n → Bool := fun x y => decide (π.eval x y == pcFn (by omega) k x y)
  have hpart := dsLeaves_partition_count (by omega : 0 < n) π P
  have hwsum := dsLeaves_weight_sum (by omega : 0 < n) π
  have hlinv := myz25_lemma11_loop_invariant hn hk π hπ
  have hbad_bound := myz25_claim14_bad_prob hn hk π hπ
  let leaves := (runDS (by omega : 0 < n) π).leaves
  have hsplit_nat := sum_map_filter_split leaves (fun lo => lo.1.bad)
    (fun lo => rectCount P lo.1.X lo.1.Y)
  have hsplit : ((leaves.map fun lo => rectCount P lo.1.X lo.1.Y).sum : ℝ) =
      ((leaves.filter fun lo => lo.1.bad).map fun lo => (rectCount P lo.1.X lo.1.Y : ℝ)).sum +
        ((leaves.filter fun lo => !lo.1.bad).map
          fun lo => (rectCount P lo.1.X lo.1.Y : ℝ)).sum := by
    have hr : ((leaves.map fun lo => rectCount P lo.1.X lo.1.Y).sum : ℝ) =
        (((leaves.filter fun lo => lo.1.bad).map fun lo => rectCount P lo.1.X lo.1.Y).sum : ℝ) +
          (((leaves.filter fun lo => !lo.1.bad).map
            fun lo => rectCount P lo.1.X lo.1.Y).sum : ℝ) := by exact_mod_cast hsplit_nat
    rw [hr, sum_map_nat_cast, sum_map_nat_cast]
  have hbad_le : ((leaves.filter fun lo => lo.1.bad).map
      fun lo => (rectCount P lo.1.X lo.1.Y : ℝ)).sum ≤
      (dsBadLeafWeight (dsInitState (by omega)) π : ℝ) := by
    have h1 := sum_map_le_of_le_real (leaves.filter fun lo => lo.1.bad)
      (fun lo => (rectCount P lo.1.X lo.1.Y : ℝ))
      (fun lo => ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ))
      (fun lo _ => by exact_mod_cast rectCount_le_prod_length P lo.1.X lo.1.Y)
    have hbw : (dsBadLeafWeight (dsInitState (by omega)) π : ℝ) =
        ((leaves.filter fun lo => lo.1.bad).map
          fun lo => ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ)).sum := by
      dsimp only [dsBadLeafWeight, leaves, runDS]
      rw [sum_map_nat_cast]
    exact h1.trans_eq hbw.symm
  have hgood_le : ((leaves.filter fun lo => !lo.1.bad).map
      fun lo => (rectCount P lo.1.X lo.1.Y : ℝ)).sum ≤
      (((n + 1) / 2 : Nat) : ℝ) / (n : ℝ) * (27 / 25 : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) := by
    let c : ℝ := (((n + 1) / 2 : Nat) : ℝ) / (n : ℝ) * (27 / 25 : ℝ)
    have hterm : ∀ lo ∈ leaves.filter (fun lo => !lo.1.bad),
        (rectCount P lo.1.X lo.1.Y : ℝ) ≤ c * ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ) := by
      intro lo hlo
      obtain ⟨hlof, hlob⟩ := List.mem_filter.mp hlo
      have hlobF : lo.1.bad = false := Bool.eq_false_iff.mpr (by simpa using hlob)
      exact myz25_claim13_general hn hk π (hlinv lo hlof) hlobF
    have h1 := sum_map_le_of_le_real (leaves.filter fun lo => !lo.1.bad)
      (fun lo => (rectCount P lo.1.X lo.1.Y : ℝ))
      (fun lo => c * ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ)) hterm
    rw [sum_map_const_mul_real] at h1
    have h2 := sum_filter_le_all_real leaves (fun lo => !lo.1.bad)
      (fun lo => ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    have hw_r : (leaves.map fun lo => ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ)).sum =
        ((n ^ (2 * n) : Nat) : ℝ) := by
      rw [← sum_map_nat_cast]
      exact_mod_cast hwsum
    have hc0 : 0 ≤ c := by dsimp only [c]; positivity
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq hw_r) hc0)
  have hpart_r : (rectCount P (allXDom n n) (allXDom n n) : ℝ) =
      ((leaves.map fun lo => rectCount P lo.1.X lo.1.Y).sum : ℝ) := by exact_mod_cast hpart.symm
  rw [show rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y))
      (allXDom n n) (allXDom n n) = rectCount P (allXDom n n) (allXDom n n) from rfl,
    hpart_r, hsplit]
  linarith

/-! ## Section 3: Average Fixed-Coordinate Potential (`Lemma 15`) -/

private structure DSRectInv (n : Nat) (st : DSState n) : Prop where
  X_ne : st.X ≠ []
  Y_ne : st.Y ≠ []
  X_nd : st.X.Nodup
  Y_nd : st.Y.Nodup
  aliveA_nd : st.aliveA.Nodup
  fixedA_nd : st.fixedA.Nodup
  aliveB_nd : st.aliveB.Nodup
  fixedB_nd : st.fixedB.Nodup
  compA : ∀ v : Fin n, v ∈ st.aliveA ↔ v ∉ st.fixedA
  compB : ∀ v : Fin n, v ∈ st.aliveB ↔ v ∉ st.fixedB
  fixedA_const : ∀ v ∈ st.fixedA, ∃ α : Fin n, ∀ x ∈ st.X, x v = α
  fixedB_const : ∀ v ∈ st.fixedB, ∃ β : Fin n, ∀ y ∈ st.Y, y v = β

private theorem dsRectInv_init {n : Nat} (hn : 0 < n) :
    DSRectInv n (dsInitState hn) := by
  have hne : allXDom n n ≠ [] := by
    intro h
    have hlen := allXDom_length n n
    rw [h, List.length_nil] at hlen
    have hpos : 0 < n ^ n := Nat.pow_pos hn
    omega
  exact
    { X_ne := hne
      Y_ne := hne
      X_nd := allXDom_nodup n n
      Y_nd := allXDom_nodup n n
      aliveA_nd := List.nodup_finRange n
      fixedA_nd := List.nodup_nil
      aliveB_nd := List.nodup_finRange n
      fixedB_nd := List.nodup_nil
      compA := fun _ => by simp [dsInitState]
      compB := fun _ => by simp [dsInitState]
      fixedA_const := fun _ hv => False.elim (List.not_mem_nil hv)
      fixedB_const := fun _ hv => False.elim (List.not_mem_nil hv) }

private theorem dsRectInv_stepAlice {n : Nat} {st : DSState n} (hr : DSRectInv n st)
    {Xh : List (XDom n n)} (hXhnd : Xh.Nodup) (hXhsub : ∀ x ∈ Xh, x ∈ st.X)
    {p : MYZCarvedPiece n n} (hp : p ∈ myzDensityPartition Xh st.aliveA) (isEnd : Bool) :
    DSRectInv n (dsStepAlice st isEnd p) := by
  have hpart := myz25_lemma8_density_restoring_partition Xh st.aliveA hXhnd hr.aliveA_nd
  obtain ⟨hp_pos, hp_nd, hp_Ind, hp_Isub, hp_Xsub, hp_fix, _, _, _, _⟩ := hpart.2.2.2.1 p hp
  have hfixA_nd : (st.fixedA ++ p.I).Nodup := by
    rw [List.nodup_append]
    refine ⟨hr.fixedA_nd, hp_Ind, fun a ha b hb hab => ?_⟩
    subst hab
    exact (hr.compA a).mp (hp_Isub a hb) ha
  have hcompA : ∀ v : Fin n,
      v ∈ (st.aliveA.filter fun v => decide (v ∉ p.I)) ↔ v ∉ st.fixedA ++ p.I := by
    intro v
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, not_or]
    exact ⟨fun ⟨ha, hni⟩ => ⟨fun hf => (hr.compA v).mp ha hf, hni⟩,
      fun ⟨hnf, hni⟩ => ⟨(hr.compA v).mpr hnf, hni⟩⟩
  have hfixA_const : ∀ v ∈ st.fixedA ++ p.I, ∃ α : Fin n, ∀ x ∈ p.elems, x v = α := by
    intro v hv
    rcases List.mem_append.mp hv with ho | hnew
    · obtain ⟨α, hα⟩ := hr.fixedA_const v ho
      exact ⟨α, fun x hx => hα x (hXhsub x (hp_Xsub x hx))⟩
    · exact ⟨p.β v, fun x hx => hp_fix x hx v hnew⟩
  exact
    { X_ne := List.ne_nil_of_length_pos hp_pos
      Y_ne := hr.Y_ne
      X_nd := hp_nd
      Y_nd := hr.Y_nd
      aliveA_nd := hr.aliveA_nd.filter _
      fixedA_nd := hfixA_nd
      aliveB_nd := hr.aliveB_nd
      fixedB_nd := hr.fixedB_nd
      compA := hcompA
      compB := hr.compB
      fixedA_const := hfixA_const
      fixedB_const := hr.fixedB_const }

private theorem dsRectInv_stepBob {n : Nat} {st : DSState n} (hr : DSRectInv n st)
    {Yh : List (XDom n n)} (hYhnd : Yh.Nodup) (hYhsub : ∀ y ∈ Yh, y ∈ st.Y)
    {p : MYZCarvedPiece n n} (hp : p ∈ myzDensityPartition Yh st.aliveB) (isEnd : Bool) :
    DSRectInv n (dsStepBob st isEnd p) := by
  have hpart := myz25_lemma8_density_restoring_partition Yh st.aliveB hYhnd hr.aliveB_nd
  obtain ⟨hp_pos, hp_nd, hp_Ind, hp_Isub, hp_Ysub, hp_fix, _, _, _, _⟩ := hpart.2.2.2.1 p hp
  have hfixB_nd : (st.fixedB ++ p.I).Nodup := by
    rw [List.nodup_append]
    refine ⟨hr.fixedB_nd, hp_Ind, fun a ha b hb hab => ?_⟩
    subst hab
    exact (hr.compB a).mp (hp_Isub a hb) ha
  have hcompB : ∀ v : Fin n,
      v ∈ (st.aliveB.filter fun v => decide (v ∉ p.I)) ↔ v ∉ st.fixedB ++ p.I := by
    intro v
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, not_or]
    exact ⟨fun ⟨hb, hni⟩ => ⟨fun hf => (hr.compB v).mp hb hf, hni⟩,
      fun ⟨hnf, hni⟩ => ⟨(hr.compB v).mpr hnf, hni⟩⟩
  have hfixB_const : ∀ v ∈ st.fixedB ++ p.I, ∃ β : Fin n, ∀ y ∈ p.elems, y v = β := by
    intro v hv
    rcases List.mem_append.mp hv with ho | hnew
    · obtain ⟨β, hβ⟩ := hr.fixedB_const v ho
      exact ⟨β, fun y hy => hβ y (hYhsub y (hp_Ysub y hy))⟩
    · exact ⟨p.β v, fun y hy => hp_fix y hy v hnew⟩
  exact
    { X_ne := hr.X_ne
      Y_ne := List.ne_nil_of_length_pos hp_pos
      X_nd := hr.X_nd
      Y_nd := hp_nd
      aliveA_nd := hr.aliveA_nd
      fixedA_nd := hr.fixedA_nd
      aliveB_nd := hr.aliveB_nd.filter _
      fixedB_nd := hfixB_nd
      compA := hr.compA
      compB := hcompB
      fixedA_const := hr.fixedA_const
      fixedB_const := hfixB_const }

private theorem dsBuild_leaves_rectInv {n : Nat} :
    ∀ (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (st : DSState n),
      DSRectInv n st → ∀ lo ∈ (dsBuild st π).leaves, DSRectInv n lo.1
  | .leaf _, _, hr, _, hlo => by
      simp only [dsBuild, DSTree.leaves, List.mem_singleton] at hlo
      subst hlo
      exact hr
  | .alice part l r, st, hr, lo, hlo => by
      have hbranch : ∀ (Xb : List (XDom n n)) (isEnd : Bool) (buildU : DSState n → DSTree n),
          Xb.Nodup → (∀ x ∈ Xb, x ∈ st.X) →
          (∀ st', DSRectInv n st' → ∀ lo' ∈ (buildU st').leaves, DSRectInv n lo'.1) →
          ∀ lo' ∈ (dsBranchAlice st Xb isEnd buildU).flatMap DSTree.leaves,
            DSRectInv n lo'.1 := by
        intro Xb isEnd buildU hXbnd hXbsub ihu lo' hlo'
        dsimp only [dsBranchAlice] at hlo'
        by_cases hEmp : Xb.isEmpty = true
        · simp [hEmp] at hlo'
        · have hEmpF : Xb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hlo'
          cases isEnd with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, dsPieceChildrenAlice,
                List.mem_map] at hlo'
              rcases hlo' with ⟨_, ⟨p, hp, rfl⟩, hm⟩
              exact ihu _ (dsRectInv_stepAlice hr hXbnd hXbsub hp false) lo' hm
          | true =>
              simp only [↓reduceIte, List.flatMap_append, List.mem_append] at hlo'
              rcases hlo' with h0 | h1
              · split_ifs at h0 with hE0
                · cases h0
                · simp only [List.mem_flatMap, dsPieceChildrenAlice, List.mem_map] at h0
                  rcases h0 with ⟨_, ⟨p, hp, rfl⟩, hm⟩
                  exact ihu _ (dsRectInv_stepAlice hr (hXbnd.filter _)
                    (fun x hx => hXbsub x (List.mem_filter.mp hx).1) hp true) lo' hm
              · split_ifs at h1 with hE1
                · cases h1
                · simp only [List.mem_flatMap, dsPieceChildrenAlice, List.mem_map] at h1
                  rcases h1 with ⟨_, ⟨p, hp, rfl⟩, hm⟩
                  exact ihu _ (dsRectInv_stepAlice hr (hXbnd.filter _)
                    (fun x hx => hXbsub x (List.mem_filter.mp hx).1) hp true) lo' hm
      rw [dsBuild, DSTree.leaves, List.flatMap_append, List.mem_append] at hlo
      rcases hlo with hl | hr_mem
      · exact hbranch _ _ _ (hr.X_nd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
          (dsBuild_leaves_rectInv l) lo hl
      · exact hbranch _ _ _ (hr.X_nd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
          (dsBuild_leaves_rectInv r) lo hr_mem
  | .bob part l r, st, hr, lo, hlo => by
      have hbranch : ∀ (Yb : List (XDom n n)) (isEnd : Bool) (buildU : DSState n → DSTree n),
          Yb.Nodup → (∀ y ∈ Yb, y ∈ st.Y) →
          (∀ st', DSRectInv n st' → ∀ lo' ∈ (buildU st').leaves, DSRectInv n lo'.1) →
          ∀ lo' ∈ (dsBranchBob st Yb isEnd buildU).flatMap DSTree.leaves,
            DSRectInv n lo'.1 := by
        intro Yb isEnd buildU hYbnd hYbsub ihu lo' hlo'
        dsimp only [dsBranchBob] at hlo'
        by_cases hEmp : Yb.isEmpty = true
        · simp [hEmp] at hlo'
        · have hEmpF : Yb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
          simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hlo'
          cases isEnd with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, dsPieceChildrenBob,
                List.mem_map] at hlo'
              rcases hlo' with ⟨_, ⟨p, hp, rfl⟩, hm⟩
              exact ihu _ (dsRectInv_stepBob hr hYbnd hYbsub hp false) lo' hm
          | true =>
              simp only [↓reduceIte, List.flatMap_append, List.mem_append] at hlo'
              rcases hlo' with h0 | h1
              · split_ifs at h0 with hE0
                · cases h0
                · simp only [List.mem_flatMap, dsPieceChildrenBob, List.mem_map] at h0
                  rcases h0 with ⟨_, ⟨p, hp, rfl⟩, hm⟩
                  exact ihu _ (dsRectInv_stepBob hr (hYbnd.filter _)
                    (fun y hy => hYbsub y (List.mem_filter.mp hy).1) hp true) lo' hm
              · split_ifs at h1 with hE1
                · cases h1
                · simp only [List.mem_flatMap, dsPieceChildrenBob, List.mem_map] at h1
                  rcases h1 with ⟨_, ⟨p, hp, rfl⟩, hm⟩
                  exact ihu _ (dsRectInv_stepBob hr (hYbnd.filter _)
                    (fun y hy => hYbsub y (List.mem_filter.mp hy).1) hp true) lo' hm
      rw [dsBuild, DSTree.leaves, List.flatMap_append, List.mem_append] at hlo
      rcases hlo with hl | hr_mem
      · exact hbranch _ _ _ (hr.Y_nd.filter _) (fun y hy => (List.mem_filter.mp hy).1)
          (dsBuild_leaves_rectInv l) lo hl
      · exact hbranch _ _ _ (hr.Y_nd.filter _) (fun y hy => (List.mem_filter.mp hy).1)
          (dsBuild_leaves_rectInv r) lo hr_mem

private theorem alive_add_fixed_eq {n : Nat} (alive fixed : List (Fin n))
    (hand : alive.Nodup) (hfnd : fixed.Nodup) (hcomp : ∀ v : Fin n, v ∈ alive ↔ v ∉ fixed) :
    alive.length + fixed.length = n := by
  have hnd : (alive ++ fixed).Nodup := by
    rw [List.nodup_append]
    exact ⟨hand, hfnd, fun a ha b hb hab => (hcomp a).mp ha (hab ▸ hb)⟩
  have hperm : (alive ++ fixed).Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr fun v => ?_
    simp only [List.mem_append, List.mem_finRange, iff_true]
    by_cases hf : v ∈ fixed
    · exact Or.inr hf
    · exact Or.inl ((hcomp v).mpr hf)
  have hlen := hperm.length_eq
  rwa [List.length_append, List.length_finRange] at hlen

private theorem alive_filter_length_eq {n : Nat} (alive I : List (Fin n))
    (hand : alive.Nodup) (hInd : I.Nodup) (hsub : ∀ v ∈ I, v ∈ alive) :
    I.length ≤ alive.length ∧
      (alive.filter fun v => decide (v ∉ I)).length = alive.length - I.length := by
  have hsplit : (alive.filter fun v => decide (v ∈ I)).length +
      (alive.filter fun v => decide (v ∉ I)).length = alive.length := by
    clear hand hInd hsub
    induction alive with
    | nil => simp
    | cons a as ih =>
        simp only [List.filter_cons]
        by_cases ha : a ∈ I
        · have h1 : decide (a ∈ I) = true := decide_eq_true ha
          have h2 : decide (a ∉ I) = false := decide_eq_false (fun h => h ha)
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · have h1 : decide (a ∈ I) = false := decide_eq_false ha
          have h2 : decide (a ∉ I) = true := decide_eq_true ha
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
  have hperm : (alive.filter fun v => decide (v ∈ I)).Perm I := by
    refine (List.perm_ext_iff_of_nodup (hand.filter _) hInd).mpr fun v => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨hsub v hv, hv⟩⟩
  rw [hperm.length_eq] at hsplit
  omega

/-- Entropy-deficiency measure `D_∞(X) + D_∞(Y)` at state `st`:
`(|aliveA| + |aliveB|) * log₂ n - log₂ |X| - log₂ |Y|`. -/
noncomputable def dsDeficiency {n : Nat} (st : DSState n) : ℝ :=
  ((st.aliveA.length + st.aliveB.length : Nat) : ℝ) * Real.logb 2 n -
    Real.logb 2 st.X.length - Real.logb 2 st.Y.length

/-- Potential function `(fixedA + fixedB) + 10 * dsDeficiency st` for `Lemma 15`. -/
noncomputable def dsPotential {n : Nat} (st : DSState n) : ℝ :=
  ((st.fixedA.length + st.fixedB.length : Nat) : ℝ) + 10 * dsDeficiency st

private noncomputable def dsBasePotentialX {n : Nat} (st : DSState n)
    (Xh : List (XDom n n)) : ℝ :=
  ((st.fixedA.length + st.fixedB.length : Nat) : ℝ) +
    10 * (((st.aliveA.length + st.aliveB.length : Nat) : ℝ) * Real.logb 2 n -
      Real.logb 2 Xh.length - Real.logb 2 st.Y.length)

private noncomputable def dsBasePotentialY {n : Nat} (st : DSState n)
    (Yh : List (XDom n n)) : ℝ :=
  ((st.fixedA.length + st.fixedB.length : Nat) : ℝ) +
    10 * (((st.aliveA.length + st.aliveB.length : Nat) : ℝ) * Real.logb 2 n -
      Real.logb 2 st.X.length - Real.logb 2 Yh.length)

/-- Weighted leaf potential sum across a `DSTree n`. -/
noncomputable def dsLeafPotentialSum {n : Nat} (t : DSTree n) : ℝ :=
  (t.leaves.map fun lo => ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ) * dsPotential lo.1).sum

/-- Initial state `dsInitState` has zero deficiency and zero potential. -/
theorem dsPotential_init {n : Nat} (hn : 2 ≤ n) :
    dsDeficiency (@dsInitState n (by omega)) = 0 ∧
      dsPotential (@dsInitState n (by omega)) = 0 := by
  dsimp only [dsPotential, dsDeficiency, dsInitState]
  have hlen : ((allXDom n n).length : ℝ) = (n : ℝ) ^ n := by
    rw [allXDom_length, Nat.cast_pow]
  have hlog : Real.logb 2 ((allXDom n n).length : ℝ) = (n : ℝ) * Real.logb 2 n := by
    rw [hlen, Real.logb, Real.logb, Real.log_pow]
    ring
  rw [List.length_finRange, List.length_nil, hlog]
  push_cast
  have hdef : ((n : ℝ) + (n : ℝ)) * Real.logb 2 (n : ℝ) - (n : ℝ) * Real.logb 2 (n : ℝ) -
      (n : ℝ) * Real.logb 2 (n : ℝ) = 0 := by ring
  exact ⟨hdef, by rw [hdef]; norm_num⟩

private theorem dsDeficiency_nonneg {n : Nat} (_hn : 2 ≤ n) {st : DSState n}
    (hr : DSRectInv n st) : 0 ≤ dsDeficiency st := by
  have hA_eq := alive_add_fixed_eq st.aliveA st.fixedA hr.aliveA_nd hr.fixedA_nd hr.compA
  have hB_eq := alive_add_fixed_eq st.aliveB st.fixedB hr.aliveB_nd hr.fixedB_nd hr.compB
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil st.X hr.X_ne
  obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil st.Y hr.Y_ne
  have hfixA : ∀ x ∈ st.X, ∀ v ∈ st.fixedA, x v = x0 v := by
    intro x hx v hv
    obtain ⟨α, hα⟩ := hr.fixedA_const v hv
    rw [hα x hx, hα x0 hx0]
  have hfixB : ∀ y ∈ st.Y, ∀ v ∈ st.fixedB, y v = y0 v := by
    intro y hy v hv
    obtain ⟨β, hβ⟩ := hr.fixedB_const v hv
    rw [hβ y hy, hβ y0 hy0]
  have hcardX := card_xFixed_le st.X st.fixedA x0 hr.X_nd hr.fixedA_nd hfixA
  have hcardY := card_xFixed_le st.Y st.fixedB y0 hr.Y_nd hr.fixedB_nd hfixB
  have hsubA : n - st.fixedA.length = st.aliveA.length := by omega
  have hsubB : n - st.fixedB.length = st.aliveB.length := by omega
  rw [hsubA] at hcardX
  rw [hsubB] at hcardY
  have hXpos : (0 : ℝ) < st.X.length := by exact_mod_cast List.length_pos_of_ne_nil hr.X_ne
  have hYpos : (0 : ℝ) < st.Y.length := by exact_mod_cast List.length_pos_of_ne_nil hr.Y_ne
  have hXreal : (st.X.length : ℝ) ≤ (n : ℝ) ^ st.aliveA.length := by exact_mod_cast hcardX
  have hYreal : (st.Y.length : ℝ) ≤ (n : ℝ) ^ st.aliveB.length := by exact_mod_cast hcardY
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX := div_le_div_of_nonneg_right (Real.log_le_log hXpos hXreal) hlog2_pos.le
  have hlogY := div_le_div_of_nonneg_right (Real.log_le_log hYpos hYreal) hlog2_pos.le
  rw [Real.log_pow] at hlogX hlogY
  dsimp only [dsDeficiency]
  simp only [Real.logb, Nat.cast_add]
  have hX' : Real.log st.X.length / Real.log 2 ≤
      (st.aliveA.length : ℝ) * (Real.log n / Real.log 2) := by
    have hr1 : (st.aliveA.length : ℝ) * Real.log n / Real.log 2 =
        (st.aliveA.length : ℝ) * (Real.log n / Real.log 2) := by ring
    linarith
  have hY' : Real.log st.Y.length / Real.log 2 ≤
      (st.aliveB.length : ℝ) * (Real.log n / Real.log 2) := by
    have hr2 : (st.aliveB.length : ℝ) * Real.log n / Real.log 2 =
        (st.aliveB.length : ℝ) * (Real.log n / Real.log 2) := by ring
    linarith
  linarith

private theorem binary_split_log_le (a b : Nat) (htot : 0 < a + b) :
    (a : ℝ) * (Real.logb 2 ((a + b : Nat) : ℝ) - Real.logb 2 (a : ℝ)) +
      (b : ℝ) * (Real.logb 2 ((a + b : Nat) : ℝ) - Real.logb 2 (b : ℝ)) ≤
      ((a + b : Nat) : ℝ) := by
  have hbin := myz25_e1_binary_split_entropy_le a b htot
  let t : ℝ := ((a + b : Nat) : ℝ)
  have ht_pos : 0 < t := Nat.cast_pos.mpr htot
  have hterm : ∀ x : Nat,
      (x : ℝ) * (Real.logb 2 t - Real.logb 2 (x : ℝ)) =
        t * (if x = 0 then 0 else ((x : ℝ) / t) * Real.logb 2 (t / (x : ℝ))) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
      simp only [hx, ↓reduceIte, Real.logb, Real.log_div ht_pos.ne' hx_pos.ne']
      field_simp [ht_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hbin ht_pos.le
  rw [mul_add, ← hterm a, ← hterm b, mul_one] at hmul
  exact hmul

private theorem sum_map_flatMap_real {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_map_add_real {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sum_suffixEntropyLog2_mul_pieces {n : Nat} :
    ∀ (pieces : List (MYZCarvedPiece n n)) (tot : Nat),
      0 < tot →
      (∀ p ∈ pieces, 0 < p.elems.length ∧ 0 < p.remLen) →
      (∀ i (hi : i < pieces.length),
        (pieces[i]'hi).remLen = ((pieces.drop i).flatMap MYZCarvedPiece.elems).length) →
      (pieces.map fun p => (p.elems.length : ℝ) * Real.logb 2 ((tot : ℝ) / (p.remLen : ℝ))).sum =
        (tot : ℝ) * suffixEntropyLog2 (pieces.map fun p => p.elems.length) tot
  | [], _, _, _, _ => by simp [suffixEntropyLog2]
  | p :: ps, tot, htot, hpos, hsuf => by
      have hp_pos := hpos p List.mem_cons_self
      have hp_ne : p.elems.length ≠ 0 := Nat.ne_of_gt hp_pos.1
      have htot_pos : (0 : ℝ) < tot := Nat.cast_pos.mpr htot
      have hrem0 : p.remLen = p.elems.length + (ps.map fun q => q.elems.length).sum := by
        have h0 := hsuf 0 (by simp)
        simp only [List.getElem_cons_zero, List.drop_zero, List.flatMap_cons, List.length_append] at h0
        have hfl : (ps.flatMap MYZCarvedPiece.elems).length =
            (ps.map fun q => q.elems.length).sum := by
          clear h0 hpos hsuf
          induction ps with
          | nil => simp
          | cons q qs ihq => simp [List.flatMap_cons, List.length_append, ihq]
        omega
      have hsuf' : ∀ i (hi : i < ps.length),
          (ps[i]'hi).remLen = ((ps.drop i).flatMap MYZCarvedPiece.elems).length := by
        intro i hi
        have h := hsuf (i + 1) (Nat.succ_lt_succ hi)
        simpa using h
      have ih := sum_suffixEntropyLog2_mul_pieces ps tot htot
        (fun q hq => hpos q (List.mem_cons_of_mem p hq)) hsuf'
      simp only [List.map_cons, List.sum_cons, suffixEntropyLog2, mul_add] at ih ⊢
      rw [ih]
      congr 1
      rw [hrem0]
      simp only [hp_ne, ↓reduceIte]
      have hdiv_r : (tot : ℝ) * (((p.elems.length : ℝ) / (tot : ℝ)) *
          Real.logb 2 ((tot : ℝ) /
            (((p.elems.length + (List.map (fun q => q.elems.length) ps).sum : Nat) : ℝ)))) =
          (p.elems.length : ℝ) * Real.logb 2 ((tot : ℝ) /
            (((p.elems.length + (List.map (fun q => q.elems.length) ps).sum : Nat) : ℝ))) := by
        field_simp [htot_pos.ne']
      simpa using hdiv_r.symm

private theorem pieces_elems_sum_eq_length {n : Nat} (Xh : List (XDom n n))
    (alive : List (Fin n)) (hXhnd : Xh.Nodup) (hand : alive.Nodup) :
    ((myzDensityPartition Xh alive).map fun p => p.elems.length).sum = Xh.length := by
  have hpart := myz25_lemma8_density_restoring_partition Xh alive hXhnd hand
  have hfl : ((myzDensityPartition Xh alive).flatMap MYZCarvedPiece.elems).length =
      ((myzDensityPartition Xh alive).map fun p => p.elems.length).sum := by
    clear hpart
    induction myzDensityPartition Xh alive with
    | nil => simp
    | cons p ps ih => simp [List.flatMap_cons, List.length_append, ih]
  rw [← hfl, hpart.2.2.1]

private theorem dsPieceChildrenAlice_potential_le {n : Nat} (hn : 2 ≤ n)
    (st : DSState n) (isEnd : Bool) (Xh : List (XDom n n)) (hr : DSRectInv n st)
    (hXhne : Xh ≠ []) (hXhnd : Xh.Nodup) (buildU : DSState n → DSTree n) (c : Nat)
    (ihu : ∀ p ∈ myzDensityPartition Xh st.aliveA,
      dsLeafPotentialSum (buildU (dsStepAlice st isEnd p)) ≤
        ((p.elems.length * st.Y.length : Nat) : ℝ) *
          (dsPotential (dsStepAlice st isEnd p) + 35 * (c : ℝ))) :
    ((dsPieceChildrenAlice st isEnd (myzDensityPartition Xh st.aliveA) buildU).map
        dsLeafPotentialSum).sum ≤
      ((Xh.length * st.Y.length : Nat) : ℝ) * (dsBasePotentialX st Xh + 15 + 35 * (c : ℝ)) := by
  let pieces := myzDensityPartition Xh st.aliveA
  have hpart := myz25_lemma8_density_restoring_partition Xh st.aliveA hXhnd hr.aliveA_nd
  have hsum_len : (pieces.map fun p => p.elems.length).sum = Xh.length :=
    pieces_elems_sum_eq_length Xh st.aliveA hXhnd hr.aliveA_nd
  have hXh_pos : 0 < Xh.length := List.length_pos_of_ne_nil hXhne
  have hpiece_pot : ∀ p ∈ pieces,
      dsPotential (dsStepAlice st isEnd p) ≤
        dsBasePotentialX st Xh + 10 * Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ)) := by
    intro p hp
    obtain ⟨hp_pos, _, hp_Ind, hp_Isub, _, _, _, hp_rem_pos, _, hp_pow10⟩ := hpart.2.2.2.1 p hp
    obtain ⟨hp_Ile, haliveA'⟩ := alive_filter_length_eq st.aliveA p.I hr.aliveA_nd hp_Ind hp_Isub
    have hlem8 := myz25_lemma8_deficiency_real (by omega : 1 ≤ n) hXhne hp_pos hp_rem_pos
      hp_Ile hp_pow10
    dsimp only [dsPotential, dsDeficiency, dsStepAlice, dsBasePotentialX]
    rw [haliveA', List.length_append]
    push_cast
    linarith
  have h1 : ((dsPieceChildrenAlice st isEnd pieces buildU).map dsLeafPotentialSum).sum =
      (pieces.map fun p => dsLeafPotentialSum (buildU (dsStepAlice st isEnd p))).sum := by
    dsimp only [dsPieceChildrenAlice]
    rw [List.map_map]
    rfl
  rw [h1]
  have h2 := sum_map_le_of_le_real pieces
    (fun p => dsLeafPotentialSum (buildU (dsStepAlice st isEnd p)))
    (fun p => ((p.elems.length * st.Y.length : Nat) : ℝ) *
      ((dsBasePotentialX st Xh + 35 * (c : ℝ)) +
        10 * Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ))))
    fun p hp => by
      have hih := ihu p hp
      have hp_le := hpiece_pot p hp
      have hw0 : (0 : ℝ) ≤ ((p.elems.length * st.Y.length : Nat) : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left (by linarith : dsPotential (dsStepAlice st isEnd p) +
        35 * (c : ℝ) ≤ (dsBasePotentialX st Xh + 35 * (c : ℝ)) +
        10 * Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ))) hw0
      exact hih.trans hmul
  have hsplit : (pieces.map fun p => ((p.elems.length * st.Y.length : Nat) : ℝ) *
      ((dsBasePotentialX st Xh + 35 * (c : ℝ)) +
        10 * Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ)))).sum =
      ((Xh.length * st.Y.length : Nat) : ℝ) * (dsBasePotentialX st Xh + 35 * (c : ℝ)) +
        10 * (st.Y.length : ℝ) *
          (pieces.map fun p => (p.elems.length : ℝ) *
            Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ))).sum := by
    have hadd := sum_map_add_real pieces
      (fun p => ((p.elems.length * st.Y.length : Nat) : ℝ) * (dsBasePotentialX st Xh + 35 * (c : ℝ)))
      (fun p => ((p.elems.length * st.Y.length : Nat) : ℝ) *
        (10 * Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ))))
    have hre1 : (pieces.map fun p => ((p.elems.length * st.Y.length : Nat) : ℝ) *
        (dsBasePotentialX st Xh + 35 * (c : ℝ))).sum =
        ((Xh.length * st.Y.length : Nat) : ℝ) * (dsBasePotentialX st Xh + 35 * (c : ℝ)) := by
      have hm1 : (pieces.map fun p => ((p.elems.length * st.Y.length : Nat) : ℝ) *
          (dsBasePotentialX st Xh + 35 * (c : ℝ))).sum =
          (pieces.map fun p => ((st.Y.length : ℝ) * (dsBasePotentialX st Xh + 35 * (c : ℝ))) *
            (p.elems.length : ℝ)).sum := by
        congr 1; apply List.map_congr_left; intro p _; rw [Nat.cast_mul]; ring
      rw [hm1, sum_map_const_mul_real, ← sum_map_nat_cast, hsum_len, Nat.cast_mul]
      ring
    have hre2 : (pieces.map fun p => ((p.elems.length * st.Y.length : Nat) : ℝ) *
        (10 * Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ)))).sum =
        10 * (st.Y.length : ℝ) * (pieces.map fun p =>
          (p.elems.length : ℝ) * Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ))).sum := by
      have hm2 : (pieces.map fun p => ((p.elems.length * st.Y.length : Nat) : ℝ) *
          (10 * Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ)))).sum =
          (pieces.map fun p => (10 * (st.Y.length : ℝ)) *
            ((p.elems.length : ℝ) * Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ)))).sum := by
        congr 1; apply List.map_congr_left; intro p _; rw [Nat.cast_mul]; ring
      rw [hm2, sum_map_const_mul_real]
    have hcongr_sum : (pieces.map fun p => ((p.elems.length * st.Y.length : Nat) : ℝ) *
        ((dsBasePotentialX st Xh + 35 * (c : ℝ)) +
          10 * Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ)))).sum =
        (pieces.map fun p => ((p.elems.length * st.Y.length : Nat) : ℝ) *
          (dsBasePotentialX st Xh + 35 * (c : ℝ)) +
          ((p.elems.length * st.Y.length : Nat) : ℝ) *
            (10 * Real.logb 2 ((Xh.length : ℝ) / (p.remLen : ℝ)))).sum := by
      congr 1; apply List.map_congr_left; intro p _; ring
    rw [hcongr_sum, hadd, hre1, hre2]
  have hsuf_eq := sum_suffixEntropyLog2_mul_pieces pieces Xh.length hXh_pos
    (fun p hp => let h := hpart.2.2.2.1 p hp; ⟨h.1, h.2.2.2.2.2.2.2.1⟩)
    hpart.2.2.2.2
  have hsent := (myz25_e1_suffix_entropy_sum_le (pieces.map fun p => p.elems.length)
    (by rw [hsum_len]; exact hXh_pos)).2
  rw [hsum_len] at hsent
  have hY0 : (0 : ℝ) ≤ st.Y.length := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ Xh.length := Nat.cast_nonneg _
  have hrem_le : 10 * (st.Y.length : ℝ) * ((Xh.length : ℝ) *
      suffixEntropyLog2 (pieces.map fun p => p.elems.length) Xh.length) ≤
      ((Xh.length * st.Y.length : Nat) : ℝ) * 15 := by
    have hm := mul_le_mul_of_nonneg_left hsent (by positivity : 0 ≤ 10 * (st.Y.length : ℝ) * (Xh.length : ℝ))
    rw [Nat.cast_mul]
    linarith
  rw [hsuf_eq] at hsplit
  have h3 : ((Xh.length * st.Y.length : Nat) : ℝ) * (dsBasePotentialX st Xh + 35 * (c : ℝ)) +
      ((Xh.length * st.Y.length : Nat) : ℝ) * 15 =
      ((Xh.length * st.Y.length : Nat) : ℝ) * (dsBasePotentialX st Xh + 15 + 35 * (c : ℝ)) := by
    ring
  linarith

private theorem dsPieceChildrenBob_potential_le {n : Nat} (hn : 2 ≤ n)
    (st : DSState n) (isEnd : Bool) (Yh : List (XDom n n)) (hr : DSRectInv n st)
    (hYhne : Yh ≠ []) (hYhnd : Yh.Nodup) (buildU : DSState n → DSTree n) (c : Nat)
    (ihu : ∀ p ∈ myzDensityPartition Yh st.aliveB,
      dsLeafPotentialSum (buildU (dsStepBob st isEnd p)) ≤
        ((st.X.length * p.elems.length : Nat) : ℝ) *
          (dsPotential (dsStepBob st isEnd p) + 35 * (c : ℝ))) :
    ((dsPieceChildrenBob st isEnd (myzDensityPartition Yh st.aliveB) buildU).map
        dsLeafPotentialSum).sum ≤
      ((st.X.length * Yh.length : Nat) : ℝ) * (dsBasePotentialY st Yh + 15 + 35 * (c : ℝ)) := by
  let pieces := myzDensityPartition Yh st.aliveB
  have hpart := myz25_lemma8_density_restoring_partition Yh st.aliveB hYhnd hr.aliveB_nd
  have hsum_len : (pieces.map fun p => p.elems.length).sum = Yh.length :=
    pieces_elems_sum_eq_length Yh st.aliveB hYhnd hr.aliveB_nd
  have hYh_pos : 0 < Yh.length := List.length_pos_of_ne_nil hYhne
  have hpiece_pot : ∀ p ∈ pieces,
      dsPotential (dsStepBob st isEnd p) ≤
        dsBasePotentialY st Yh + 10 * Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ)) := by
    intro p hp
    obtain ⟨hp_pos, _, hp_Ind, hp_Isub, _, _, _, hp_rem_pos, _, hp_pow10⟩ := hpart.2.2.2.1 p hp
    obtain ⟨hp_Ile, haliveB'⟩ := alive_filter_length_eq st.aliveB p.I hr.aliveB_nd hp_Ind hp_Isub
    have hlem8 := myz25_lemma8_deficiency_real (by omega : 1 ≤ n) hYhne hp_pos hp_rem_pos
      hp_Ile hp_pow10
    dsimp only [dsPotential, dsDeficiency, dsStepBob, dsBasePotentialY]
    rw [haliveB', List.length_append]
    push_cast
    linarith
  have h1 : ((dsPieceChildrenBob st isEnd pieces buildU).map dsLeafPotentialSum).sum =
      (pieces.map fun p => dsLeafPotentialSum (buildU (dsStepBob st isEnd p))).sum := by
    dsimp only [dsPieceChildrenBob]
    rw [List.map_map]
    rfl
  rw [h1]
  have h2 := sum_map_le_of_le_real pieces
    (fun p => dsLeafPotentialSum (buildU (dsStepBob st isEnd p)))
    (fun p => ((st.X.length * p.elems.length : Nat) : ℝ) *
      ((dsBasePotentialY st Yh + 35 * (c : ℝ)) +
        10 * Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ))))
    fun p hp => by
      have hih := ihu p hp
      have hp_le := hpiece_pot p hp
      have hw0 : (0 : ℝ) ≤ ((st.X.length * p.elems.length : Nat) : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left (by linarith : dsPotential (dsStepBob st isEnd p) +
        35 * (c : ℝ) ≤ (dsBasePotentialY st Yh + 35 * (c : ℝ)) +
        10 * Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ))) hw0
      exact hih.trans hmul
  have hsplit : (pieces.map fun p => ((st.X.length * p.elems.length : Nat) : ℝ) *
      ((dsBasePotentialY st Yh + 35 * (c : ℝ)) +
        10 * Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ)))).sum =
      ((st.X.length * Yh.length : Nat) : ℝ) * (dsBasePotentialY st Yh + 35 * (c : ℝ)) +
        10 * (st.X.length : ℝ) *
          (pieces.map fun p => (p.elems.length : ℝ) *
            Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ))).sum := by
    have hadd := sum_map_add_real pieces
      (fun p => ((st.X.length * p.elems.length : Nat) : ℝ) * (dsBasePotentialY st Yh + 35 * (c : ℝ)))
      (fun p => ((st.X.length * p.elems.length : Nat) : ℝ) *
        (10 * Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ))))
    have hre1 : (pieces.map fun p => ((st.X.length * p.elems.length : Nat) : ℝ) *
        (dsBasePotentialY st Yh + 35 * (c : ℝ))).sum =
        ((st.X.length * Yh.length : Nat) : ℝ) * (dsBasePotentialY st Yh + 35 * (c : ℝ)) := by
      have hm1 : (pieces.map fun p => ((st.X.length * p.elems.length : Nat) : ℝ) *
          (dsBasePotentialY st Yh + 35 * (c : ℝ))).sum =
          (pieces.map fun p => ((st.X.length : ℝ) * (dsBasePotentialY st Yh + 35 * (c : ℝ))) *
            (p.elems.length : ℝ)).sum := by
        congr 1; apply List.map_congr_left; intro p _; rw [Nat.cast_mul]; ring
      rw [hm1, sum_map_const_mul_real, ← sum_map_nat_cast, hsum_len, Nat.cast_mul]
      ring
    have hre2 : (pieces.map fun p => ((st.X.length * p.elems.length : Nat) : ℝ) *
        (10 * Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ)))).sum =
        10 * (st.X.length : ℝ) * (pieces.map fun p =>
          (p.elems.length : ℝ) * Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ))).sum := by
      have hm2 : (pieces.map fun p => ((st.X.length * p.elems.length : Nat) : ℝ) *
          (10 * Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ)))).sum =
          (pieces.map fun p => (10 * (st.X.length : ℝ)) *
            ((p.elems.length : ℝ) * Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ)))).sum := by
        congr 1; apply List.map_congr_left; intro p _; rw [Nat.cast_mul]; ring
      rw [hm2, sum_map_const_mul_real]
    have hcongr_sum : (pieces.map fun p => ((st.X.length * p.elems.length : Nat) : ℝ) *
        ((dsBasePotentialY st Yh + 35 * (c : ℝ)) +
          10 * Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ)))).sum =
        (pieces.map fun p => ((st.X.length * p.elems.length : Nat) : ℝ) *
          (dsBasePotentialY st Yh + 35 * (c : ℝ)) +
          ((st.X.length * p.elems.length : Nat) : ℝ) *
            (10 * Real.logb 2 ((Yh.length : ℝ) / (p.remLen : ℝ)))).sum := by
      congr 1; apply List.map_congr_left; intro p _; ring
    rw [hcongr_sum, hadd, hre1, hre2]
  have hsuf_eq := sum_suffixEntropyLog2_mul_pieces pieces Yh.length hYh_pos
    (fun p hp => let h := hpart.2.2.2.1 p hp; ⟨h.1, h.2.2.2.2.2.2.2.1⟩)
    hpart.2.2.2.2
  have hsent := (myz25_e1_suffix_entropy_sum_le (pieces.map fun p => p.elems.length)
    (by rw [hsum_len]; exact hYh_pos)).2
  rw [hsum_len] at hsent
  have hrem_le : 10 * (st.X.length : ℝ) * ((Yh.length : ℝ) *
      suffixEntropyLog2 (pieces.map fun p => p.elems.length) Yh.length) ≤
      ((st.X.length * Yh.length : Nat) : ℝ) * 15 := by
    have hm := mul_le_mul_of_nonneg_left hsent (by positivity : 0 ≤ 10 * (st.X.length : ℝ) * (Yh.length : ℝ))
    rw [Nat.cast_mul]
    linarith
  rw [hsuf_eq] at hsplit
  have h3 : ((st.X.length * Yh.length : Nat) : ℝ) * (dsBasePotentialY st Yh + 35 * (c : ℝ)) +
      ((st.X.length * Yh.length : Nat) : ℝ) * 15 =
      ((st.X.length * Yh.length : Nat) : ℝ) * (dsBasePotentialY st Yh + 15 + 35 * (c : ℝ)) := by
    ring
  linarith

private theorem filter_length_split_bool {α : Type} (l : List α) (q : α → Bool) :
    (l.filter fun x => q x == false).length + (l.filter fun x => q x == true).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons]
      cases hqa : q a <;>
        simp only [Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢ <;> omega

private theorem filter_length_split_neg {α : Type} (l : List α) (q : α → Bool) :
    (l.filter fun x => !q x).length + (l.filter q).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      cases q a <;> simp <;> omega

private theorem dsBranchAlice_potential_le {n : Nat} (hn : 2 ≤ n)
    (st : DSState n) (Xb : List (XDom n n)) (isEnd : Bool) (hr : DSRectInv n st)
    (hXbnd : Xb.Nodup) (hXbsub : ∀ x ∈ Xb, x ∈ st.X)
    (buildU : DSState n → DSTree n) (c : Nat)
    (ihu : ∀ st', DSRectInv n st' → dsLeafPotentialSum (buildU st') ≤
      ((st'.X.length * st'.Y.length : Nat) : ℝ) * (dsPotential st' + 35 * (c : ℝ))) :
    ((dsBranchAlice st Xb isEnd buildU).map dsLeafPotentialSum).sum ≤
      ((Xb.length * st.Y.length : Nat) : ℝ) * (dsBasePotentialX st Xb + 25 + 35 * (c : ℝ)) := by
  dsimp only [dsBranchAlice]
  by_cases hEmp : Xb.isEmpty = true
  · have hnil : Xb = [] := List.isEmpty_iff.mp hEmp
    subst hnil
    simp [hEmp]
  · have hEmpF : Xb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    have hXbne : Xb ≠ [] := List.ne_nil_of_length_pos (by
      by_contra h0
      have hlen0 : Xb.length = 0 := by omega
      have hnil := List.eq_nil_of_length_eq_zero hlen0
      rw [hnil] at hEmp; simp at hEmp)
    have hXb_pos : 0 < Xb.length := List.length_pos_of_ne_nil hXbne
    simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]
    cases isEnd with
    | false =>
        have hpc := dsPieceChildrenAlice_potential_le hn st false Xb hr hXbne hXbnd buildU c
          fun p hp => ihu _ (dsRectInv_stepAlice hr hXbnd hXbsub hp false)
        have hw0 : (0 : ℝ) ≤ ((Xb.length * st.Y.length : Nat) : ℝ) := Nat.cast_nonneg _
        have hle : dsBasePotentialX st Xb + 15 + 35 * (c : ℝ) ≤
            dsBasePotentialX st Xb + 25 + 35 * (c : ℝ) := by linarith
        exact hpc.trans (mul_le_mul_of_nonneg_left hle hw0)
    | true =>
        simp only [↓reduceIte, List.map_append, List.sum_append]
        let X0 := Xb.filter fun x => decide ((x st.z).val % 2 = 1) == false
        let X1 := Xb.filter fun x => decide ((x st.z).val % 2 = 1) == true
        have hc0 : ((if X0.isEmpty then [] else dsPieceChildrenAlice st true
            (myzDensityPartition X0 st.aliveA) buildU).map dsLeafPotentialSum).sum ≤
            ((X0.length * st.Y.length : Nat) : ℝ) *
              (dsBasePotentialX st X0 + 15 + 35 * (c : ℝ)) := by
          split_ifs with hE
          · have hnil : X0 = [] := List.isEmpty_iff.mp hE
            rw [hnil]; simp
          · have hne : X0 ≠ [] := by
              intro h; rw [h] at hE; simp at hE
            exact dsPieceChildrenAlice_potential_le hn st true X0 hr hne (hXbnd.filter _) buildU c
              fun p hp => ihu _ (dsRectInv_stepAlice hr (hXbnd.filter _)
                (fun x hx => hXbsub x (List.mem_filter.mp hx).1) hp true)
        have hc1 : ((if X1.isEmpty then [] else dsPieceChildrenAlice st true
            (myzDensityPartition X1 st.aliveA) buildU).map dsLeafPotentialSum).sum ≤
            ((X1.length * st.Y.length : Nat) : ℝ) *
              (dsBasePotentialX st X1 + 15 + 35 * (c : ℝ)) := by
          split_ifs with hE
          · have hnil : X1 = [] := List.isEmpty_iff.mp hE
            rw [hnil]; simp
          · have hne : X1 ≠ [] := by
              intro h; rw [h] at hE; simp at hE
            exact dsPieceChildrenAlice_potential_le hn st true X1 hr hne (hXbnd.filter _) buildU c
              fun p hp => ihu _ (dsRectInv_stepAlice hr (hXbnd.filter _)
                (fun x hx => hXbsub x (List.mem_filter.mp hx).1) hp true)
        have hlen_sum : X0.length + X1.length = Xb.length :=
          filter_length_split_bool Xb (fun x => decide ((x st.z).val % 2 = 1))
        have hbin := binary_split_log_le X0.length X1.length (by rw [hlen_sum]; exact hXb_pos)
        rw [hlen_sum] at hbin
        have hid : ∀ H : List (XDom n n),
            (H.length : ℝ) * (dsBasePotentialX st H + 15 + 35 * (c : ℝ)) =
              (H.length : ℝ) * (dsBasePotentialX st Xb + 15 + 35 * (c : ℝ)) +
                10 * ((H.length : ℝ) * (Real.logb 2 Xb.length - Real.logb 2 H.length)) := by
          intro H
          dsimp only [dsBasePotentialX]
          ring
        have hY0 : (0 : ℝ) ≤ st.Y.length := Nat.cast_nonneg _
        have hcomb : ((X0.length * st.Y.length : Nat) : ℝ) *
            (dsBasePotentialX st X0 + 15 + 35 * (c : ℝ)) +
            ((X1.length * st.Y.length : Nat) : ℝ) *
              (dsBasePotentialX st X1 + 15 + 35 * (c : ℝ)) ≤
            ((Xb.length * st.Y.length : Nat) : ℝ) *
              (dsBasePotentialX st Xb + 25 + 35 * (c : ℝ)) := by
          have hlhs : ((X0.length * st.Y.length : Nat) : ℝ) *
              (dsBasePotentialX st X0 + 15 + 35 * (c : ℝ)) +
              ((X1.length * st.Y.length : Nat) : ℝ) *
                (dsBasePotentialX st X1 + 15 + 35 * (c : ℝ)) =
              (st.Y.length : ℝ) * ((X0.length : ℝ) * (dsBasePotentialX st X0 + 15 + 35 * (c : ℝ)) +
                (X1.length : ℝ) * (dsBasePotentialX st X1 + 15 + 35 * (c : ℝ))) := by
            rw [Nat.cast_mul, Nat.cast_mul]; ring
          rw [hlhs, hid X0, hid X1]
          have hr1 : ((X0.length : ℝ) * (dsBasePotentialX st Xb + 15 + 35 * (c : ℝ)) +
              10 * ((X0.length : ℝ) * (Real.logb 2 Xb.length - Real.logb 2 X0.length))) +
              ((X1.length : ℝ) * (dsBasePotentialX st Xb + 15 + 35 * (c : ℝ)) +
                10 * ((X1.length : ℝ) * (Real.logb 2 Xb.length - Real.logb 2 X1.length))) =
              ((X0.length + X1.length : Nat) : ℝ) * (dsBasePotentialX st Xb + 15 + 35 * (c : ℝ)) +
                10 * ((X0.length : ℝ) * (Real.logb 2 Xb.length - Real.logb 2 X0.length) +
                  (X1.length : ℝ) * (Real.logb 2 Xb.length - Real.logb 2 X1.length)) := by
            push_cast; ring
          rw [hr1, hlen_sum]
          have hstep : ((Xb.length : ℝ) * (dsBasePotentialX st Xb + 15 + 35 * (c : ℝ)) +
              10 * ((X0.length : ℝ) * (Real.logb 2 Xb.length - Real.logb 2 X0.length) +
                (X1.length : ℝ) * (Real.logb 2 Xb.length - Real.logb 2 X1.length))) ≤
              (Xb.length : ℝ) * (dsBasePotentialX st Xb + 25 + 35 * (c : ℝ)) := by
            linarith
          have hm := mul_le_mul_of_nonneg_left hstep hY0
          rw [Nat.cast_mul]
          linarith
        linarith

private theorem dsBranchBob_potential_le {n : Nat} (hn : 2 ≤ n)
    (st : DSState n) (Yb : List (XDom n n)) (isEnd : Bool) (hr : DSRectInv n st)
    (hYbnd : Yb.Nodup) (hYbsub : ∀ y ∈ Yb, y ∈ st.Y)
    (buildU : DSState n → DSTree n) (c : Nat)
    (ihu : ∀ st', DSRectInv n st' → dsLeafPotentialSum (buildU st') ≤
      ((st'.X.length * st'.Y.length : Nat) : ℝ) * (dsPotential st' + 35 * (c : ℝ))) :
    ((dsBranchBob st Yb isEnd buildU).map dsLeafPotentialSum).sum ≤
      ((st.X.length * Yb.length : Nat) : ℝ) * (dsBasePotentialY st Yb + 25 + 35 * (c : ℝ)) := by
  dsimp only [dsBranchBob]
  by_cases hEmp : Yb.isEmpty = true
  · have hnil : Yb = [] := List.isEmpty_iff.mp hEmp
    subst hnil
    simp [hEmp]
  · have hEmpF : Yb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    have hYbne : Yb ≠ [] := List.ne_nil_of_length_pos (by
      by_contra h0
      have hlen0 : Yb.length = 0 := by omega
      have hnil := List.eq_nil_of_length_eq_zero hlen0
      rw [hnil] at hEmp; simp at hEmp)
    have hYb_pos : 0 < Yb.length := List.length_pos_of_ne_nil hYbne
    simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]
    cases isEnd with
    | false =>
        have hpc := dsPieceChildrenBob_potential_le hn st false Yb hr hYbne hYbnd buildU c
          fun p hp => ihu _ (dsRectInv_stepBob hr hYbnd hYbsub hp false)
        have hw0 : (0 : ℝ) ≤ ((st.X.length * Yb.length : Nat) : ℝ) := Nat.cast_nonneg _
        have hle : dsBasePotentialY st Yb + 15 + 35 * (c : ℝ) ≤
            dsBasePotentialY st Yb + 25 + 35 * (c : ℝ) := by linarith
        exact hpc.trans (mul_le_mul_of_nonneg_left hle hw0)
    | true =>
        simp only [↓reduceIte, List.map_append, List.sum_append]
        let Y0 := Yb.filter fun y => decide ((y st.z).val % 2 = 1) == false
        let Y1 := Yb.filter fun y => decide ((y st.z).val % 2 = 1) == true
        have hc0 : ((if Y0.isEmpty then [] else dsPieceChildrenBob st true
            (myzDensityPartition Y0 st.aliveB) buildU).map dsLeafPotentialSum).sum ≤
            ((st.X.length * Y0.length : Nat) : ℝ) *
              (dsBasePotentialY st Y0 + 15 + 35 * (c : ℝ)) := by
          split_ifs with hE
          · have hnil : Y0 = [] := List.isEmpty_iff.mp hE
            rw [hnil]; simp
          · have hne : Y0 ≠ [] := by
              intro h; rw [h] at hE; simp at hE
            exact dsPieceChildrenBob_potential_le hn st true Y0 hr hne (hYbnd.filter _) buildU c
              fun p hp => ihu _ (dsRectInv_stepBob hr (hYbnd.filter _)
                (fun y hy => hYbsub y (List.mem_filter.mp hy).1) hp true)
        have hc1 : ((if Y1.isEmpty then [] else dsPieceChildrenBob st true
            (myzDensityPartition Y1 st.aliveB) buildU).map dsLeafPotentialSum).sum ≤
            ((st.X.length * Y1.length : Nat) : ℝ) *
              (dsBasePotentialY st Y1 + 15 + 35 * (c : ℝ)) := by
          split_ifs with hE
          · have hnil : Y1 = [] := List.isEmpty_iff.mp hE
            rw [hnil]; simp
          · have hne : Y1 ≠ [] := by
              intro h; rw [h] at hE; simp at hE
            exact dsPieceChildrenBob_potential_le hn st true Y1 hr hne (hYbnd.filter _) buildU c
              fun p hp => ihu _ (dsRectInv_stepBob hr (hYbnd.filter _)
                (fun y hy => hYbsub y (List.mem_filter.mp hy).1) hp true)
        have hlen_sum : Y0.length + Y1.length = Yb.length :=
          filter_length_split_bool Yb (fun y => decide ((y st.z).val % 2 = 1))
        have hbin := binary_split_log_le Y0.length Y1.length (by rw [hlen_sum]; exact hYb_pos)
        rw [hlen_sum] at hbin
        have hid : ∀ H : List (XDom n n),
            (H.length : ℝ) * (dsBasePotentialY st H + 15 + 35 * (c : ℝ)) =
              (H.length : ℝ) * (dsBasePotentialY st Yb + 15 + 35 * (c : ℝ)) +
                10 * ((H.length : ℝ) * (Real.logb 2 Yb.length - Real.logb 2 H.length)) := by
          intro H
          dsimp only [dsBasePotentialY]
          ring
        have hX0 : (0 : ℝ) ≤ st.X.length := Nat.cast_nonneg _
        have hcomb : ((st.X.length * Y0.length : Nat) : ℝ) *
            (dsBasePotentialY st Y0 + 15 + 35 * (c : ℝ)) +
            ((st.X.length * Y1.length : Nat) : ℝ) *
              (dsBasePotentialY st Y1 + 15 + 35 * (c : ℝ)) ≤
            ((st.X.length * Yb.length : Nat) : ℝ) *
              (dsBasePotentialY st Yb + 25 + 35 * (c : ℝ)) := by
          have hlhs : ((st.X.length * Y0.length : Nat) : ℝ) *
              (dsBasePotentialY st Y0 + 15 + 35 * (c : ℝ)) +
              ((st.X.length * Y1.length : Nat) : ℝ) *
                (dsBasePotentialY st Y1 + 15 + 35 * (c : ℝ)) =
              (st.X.length : ℝ) * ((Y0.length : ℝ) * (dsBasePotentialY st Y0 + 15 + 35 * (c : ℝ)) +
                (Y1.length : ℝ) * (dsBasePotentialY st Y1 + 15 + 35 * (c : ℝ))) := by
            rw [Nat.cast_mul, Nat.cast_mul]; ring
          rw [hlhs, hid Y0, hid Y1]
          have hr1 : ((Y0.length : ℝ) * (dsBasePotentialY st Yb + 15 + 35 * (c : ℝ)) +
              10 * ((Y0.length : ℝ) * (Real.logb 2 Yb.length - Real.logb 2 Y0.length))) +
              ((Y1.length : ℝ) * (dsBasePotentialY st Yb + 15 + 35 * (c : ℝ)) +
                10 * ((Y1.length : ℝ) * (Real.logb 2 Yb.length - Real.logb 2 Y1.length))) =
              ((Y0.length + Y1.length : Nat) : ℝ) * (dsBasePotentialY st Yb + 15 + 35 * (c : ℝ)) +
                10 * ((Y0.length : ℝ) * (Real.logb 2 Yb.length - Real.logb 2 Y0.length) +
                  (Y1.length : ℝ) * (Real.logb 2 Yb.length - Real.logb 2 Y1.length)) := by
            push_cast; ring
          rw [hr1, hlen_sum]
          have hstep : ((Yb.length : ℝ) * (dsBasePotentialY st Yb + 15 + 35 * (c : ℝ)) +
              10 * ((Y0.length : ℝ) * (Real.logb 2 Yb.length - Real.logb 2 Y0.length) +
                (Y1.length : ℝ) * (Real.logb 2 Yb.length - Real.logb 2 Y1.length))) ≤
              (Yb.length : ℝ) * (dsBasePotentialY st Yb + 25 + 35 * (c : ℝ)) := by
            linarith
          have hm := mul_le_mul_of_nonneg_left hstep hX0
          rw [Nat.cast_mul]
          linarith
        linarith

private theorem dsBuild_potential_sum_le {n : Nat} (hn : 2 ≤ n) :
    ∀ (π : DetCommProtocol (XDom n n) (XDom n n) Bool) (st : DSState n),
      DSRectInv n st →
      dsLeafPotentialSum (dsBuild st π) ≤
        ((st.X.length * st.Y.length : Nat) : ℝ) * (dsPotential st + 35 * (π.ccCost : ℝ))
  | .leaf out, st, _ => by
      simp [dsLeafPotentialSum, dsBuild, DSTree.leaves, DetCommProtocol.ccCost]
  | .alice part l r, st, hr => by
      let X0 := st.X.filter fun x => !part x
      let X1 := st.X.filter part
      let m := max l.ccCost r.ccCost
      have hl_c : l.ccCost ≤ m := Nat.le_max_left _ _
      have hr_c : r.ccCost ≤ m := Nat.le_max_right _ _
      have hb0 := dsBranchAlice_potential_le hn st X0 (isRoundEndChild .alice l)
        hr (hr.X_nd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
        (fun st' => dsBuild st' l) m fun st' hst' => by
          have ih := dsBuild_potential_sum_le hn l st' hst'
          have hw0 : (0 : ℝ) ≤ ((st'.X.length * st'.Y.length : Nat) : ℝ) := Nat.cast_nonneg _
          have hcm : (l.ccCost : ℝ) ≤ m := by exact_mod_cast hl_c
          exact ih.trans (mul_le_mul_of_nonneg_left (by linarith) hw0)
      have hb1 := dsBranchAlice_potential_le hn st X1 (isRoundEndChild .alice r)
        hr (hr.X_nd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
        (fun st' => dsBuild st' r) m fun st' hst' => by
          have ih := dsBuild_potential_sum_le hn r st' hst'
          have hw0 : (0 : ℝ) ≤ ((st'.X.length * st'.Y.length : Nat) : ℝ) := Nat.cast_nonneg _
          have hcm : (r.ccCost : ℝ) ≤ m := by exact_mod_cast hr_c
          exact ih.trans (mul_le_mul_of_nonneg_left (by linarith) hw0)
      have hlen_sum : X0.length + X1.length = st.X.length := filter_length_split_neg st.X part
      have hX_pos : 0 < st.X.length := List.length_pos_of_ne_nil hr.X_ne
      have hbin := binary_split_log_le X0.length X1.length (by rw [hlen_sum]; exact hX_pos)
      rw [hlen_sum] at hbin
      have hid : ∀ H : List (XDom n n),
          (H.length : ℝ) * (dsBasePotentialX st H + 25 + 35 * (m : ℝ)) =
            (H.length : ℝ) * (dsPotential st + 25 + 35 * (m : ℝ)) +
              10 * ((H.length : ℝ) * (Real.logb 2 st.X.length - Real.logb 2 H.length)) := by
        intro H
        dsimp only [dsBasePotentialX, dsPotential, dsDeficiency]
        ring
      have hY0 : (0 : ℝ) ≤ st.Y.length := Nat.cast_nonneg _
      have hcc_eq : ((DetCommProtocol.alice part l r).ccCost : ℝ) = (m : ℝ) + 1 := by
        dsimp only [DetCommProtocol.ccCost, m]; push_cast; rfl
      have hnode : dsLeafPotentialSum (dsBuild st (.alice part l r)) =
          ((dsBranchAlice st X0 (isRoundEndChild .alice l)
              (fun st' => dsBuild st' l)).map dsLeafPotentialSum).sum +
            ((dsBranchAlice st X1 (isRoundEndChild .alice r)
              (fun st' => dsBuild st' r)).map dsLeafPotentialSum).sum := by
        dsimp only [dsLeafPotentialSum]
        rw [dsBuild, DSTree.leaves, sum_map_flatMap_real, List.map_append, List.sum_append]
        rfl
      rw [hnode, hcc_eq]
      have hlhs : ((X0.length * st.Y.length : Nat) : ℝ) * (dsBasePotentialX st X0 + 25 + 35 * (m : ℝ)) +
          ((X1.length * st.Y.length : Nat) : ℝ) * (dsBasePotentialX st X1 + 25 + 35 * (m : ℝ)) =
          (st.Y.length : ℝ) * ((X0.length : ℝ) * (dsBasePotentialX st X0 + 25 + 35 * (m : ℝ)) +
            (X1.length : ℝ) * (dsBasePotentialX st X1 + 25 + 35 * (m : ℝ))) := by
        rw [Nat.cast_mul, Nat.cast_mul]; ring
      have hr1 : ((X0.length : ℝ) * (dsPotential st + 25 + 35 * (m : ℝ)) +
          10 * ((X0.length : ℝ) * (Real.logb 2 st.X.length - Real.logb 2 X0.length))) +
          ((X1.length : ℝ) * (dsPotential st + 25 + 35 * (m : ℝ)) +
            10 * ((X1.length : ℝ) * (Real.logb 2 st.X.length - Real.logb 2 X1.length))) =
          ((X0.length + X1.length : Nat) : ℝ) * (dsPotential st + 25 + 35 * (m : ℝ)) +
            10 * ((X0.length : ℝ) * (Real.logb 2 st.X.length - Real.logb 2 X0.length) +
              (X1.length : ℝ) * (Real.logb 2 st.X.length - Real.logb 2 X1.length)) := by
        push_cast; ring
      have hcomb : ((X0.length * st.Y.length : Nat) : ℝ) * (dsBasePotentialX st X0 + 25 + 35 * (m : ℝ)) +
          ((X1.length * st.Y.length : Nat) : ℝ) * (dsBasePotentialX st X1 + 25 + 35 * (m : ℝ)) ≤
          ((st.X.length * st.Y.length : Nat) : ℝ) * (dsPotential st + 35 * ((m : ℝ) + 1)) := by
        rw [hlhs, hid X0, hid X1, hr1, hlen_sum]
        have hstep : ((st.X.length : ℝ) * (dsPotential st + 25 + 35 * (m : ℝ)) +
            10 * ((X0.length : ℝ) * (Real.logb 2 st.X.length - Real.logb 2 X0.length) +
              (X1.length : ℝ) * (Real.logb 2 st.X.length - Real.logb 2 X1.length))) ≤
            (st.X.length : ℝ) * (dsPotential st + 35 * ((m : ℝ) + 1)) := by
          linarith
        have hm := mul_le_mul_of_nonneg_left hstep hY0
        rw [Nat.cast_mul]
        linarith
      linarith
  | .bob part l r, st, hr => by
      let Y0 := st.Y.filter fun y => !part y
      let Y1 := st.Y.filter part
      let m := max l.ccCost r.ccCost
      have hl_c : l.ccCost ≤ m := Nat.le_max_left _ _
      have hr_c : r.ccCost ≤ m := Nat.le_max_right _ _
      have hb0 := dsBranchBob_potential_le hn st Y0 (isRoundEndChild .bob l)
        hr (hr.Y_nd.filter _) (fun y hy => (List.mem_filter.mp hy).1)
        (fun st' => dsBuild st' l) m fun st' hst' => by
          have ih := dsBuild_potential_sum_le hn l st' hst'
          have hw0 : (0 : ℝ) ≤ ((st'.X.length * st'.Y.length : Nat) : ℝ) := Nat.cast_nonneg _
          have hcm : (l.ccCost : ℝ) ≤ m := by exact_mod_cast hl_c
          exact ih.trans (mul_le_mul_of_nonneg_left (by linarith) hw0)
      have hb1 := dsBranchBob_potential_le hn st Y1 (isRoundEndChild .bob r)
        hr (hr.Y_nd.filter _) (fun y hy => (List.mem_filter.mp hy).1)
        (fun st' => dsBuild st' r) m fun st' hst' => by
          have ih := dsBuild_potential_sum_le hn r st' hst'
          have hw0 : (0 : ℝ) ≤ ((st'.X.length * st'.Y.length : Nat) : ℝ) := Nat.cast_nonneg _
          have hcm : (r.ccCost : ℝ) ≤ m := by exact_mod_cast hr_c
          exact ih.trans (mul_le_mul_of_nonneg_left (by linarith) hw0)
      have hlen_sum : Y0.length + Y1.length = st.Y.length := filter_length_split_neg st.Y part
      have hY_pos : 0 < st.Y.length := List.length_pos_of_ne_nil hr.Y_ne
      have hbin := binary_split_log_le Y0.length Y1.length (by rw [hlen_sum]; exact hY_pos)
      rw [hlen_sum] at hbin
      have hid : ∀ H : List (XDom n n),
          (H.length : ℝ) * (dsBasePotentialY st H + 25 + 35 * (m : ℝ)) =
            (H.length : ℝ) * (dsPotential st + 25 + 35 * (m : ℝ)) +
              10 * ((H.length : ℝ) * (Real.logb 2 st.Y.length - Real.logb 2 H.length)) := by
        intro H
        dsimp only [dsBasePotentialY, dsPotential, dsDeficiency]
        ring
      have hX0 : (0 : ℝ) ≤ st.X.length := Nat.cast_nonneg _
      have hcc_eq : ((DetCommProtocol.bob part l r).ccCost : ℝ) = (m : ℝ) + 1 := by
        dsimp only [DetCommProtocol.ccCost, m]; push_cast; rfl
      have hnode : dsLeafPotentialSum (dsBuild st (.bob part l r)) =
          ((dsBranchBob st Y0 (isRoundEndChild .bob l)
              (fun st' => dsBuild st' l)).map dsLeafPotentialSum).sum +
            ((dsBranchBob st Y1 (isRoundEndChild .bob r)
              (fun st' => dsBuild st' r)).map dsLeafPotentialSum).sum := by
        dsimp only [dsLeafPotentialSum]
        rw [dsBuild, DSTree.leaves, sum_map_flatMap_real, List.map_append, List.sum_append]
        rfl
      rw [hnode, hcc_eq]
      have hlhs : ((st.X.length * Y0.length : Nat) : ℝ) * (dsBasePotentialY st Y0 + 25 + 35 * (m : ℝ)) +
          ((st.X.length * Y1.length : Nat) : ℝ) * (dsBasePotentialY st Y1 + 25 + 35 * (m : ℝ)) =
          (st.X.length : ℝ) * ((Y0.length : ℝ) * (dsBasePotentialY st Y0 + 25 + 35 * (m : ℝ)) +
            (Y1.length : ℝ) * (dsBasePotentialY st Y1 + 25 + 35 * (m : ℝ))) := by
        rw [Nat.cast_mul, Nat.cast_mul]; ring
      have hr1 : ((Y0.length : ℝ) * (dsPotential st + 25 + 35 * (m : ℝ)) +
          10 * ((Y0.length : ℝ) * (Real.logb 2 st.Y.length - Real.logb 2 Y0.length))) +
          ((Y1.length : ℝ) * (dsPotential st + 25 + 35 * (m : ℝ)) +
            10 * ((Y1.length : ℝ) * (Real.logb 2 st.Y.length - Real.logb 2 Y1.length))) =
          ((Y0.length + Y1.length : Nat) : ℝ) * (dsPotential st + 25 + 35 * (m : ℝ)) +
            10 * ((Y0.length : ℝ) * (Real.logb 2 st.Y.length - Real.logb 2 Y0.length) +
              (Y1.length : ℝ) * (Real.logb 2 st.Y.length - Real.logb 2 Y1.length)) := by
        push_cast; ring
      have hcomb : ((st.X.length * Y0.length : Nat) : ℝ) * (dsBasePotentialY st Y0 + 25 + 35 * (m : ℝ)) +
          ((st.X.length * Y1.length : Nat) : ℝ) * (dsBasePotentialY st Y1 + 25 + 35 * (m : ℝ)) ≤
          ((st.X.length * st.Y.length : Nat) : ℝ) * (dsPotential st + 35 * ((m : ℝ) + 1)) := by
        rw [hlhs, hid Y0, hid Y1, hr1, hlen_sum]
        have hstep : ((st.Y.length : ℝ) * (dsPotential st + 25 + 35 * (m : ℝ)) +
            10 * ((Y0.length : ℝ) * (Real.logb 2 st.Y.length - Real.logb 2 Y0.length) +
              (Y1.length : ℝ) * (Real.logb 2 st.Y.length - Real.logb 2 Y1.length))) ≤
            (st.Y.length : ℝ) * (dsPotential st + 35 * ((m : ℝ) + 1)) := by
          linarith
        have hm := mul_le_mul_of_nonneg_left hstep hX0
        rw [Nat.cast_mul]
        linarith
      linarith

/-- **Lemma 15 (Average Fixed-Coordinate Bound, Repaired `35 · CC(Π)`):**
For `n ≥ 2` and any deterministic protocol `π`, the leaf-weighted fixed-coordinate sum satisfies
`dsLeafFixedWeightSum (dsInitState _) π ≤ 35 * π.ccCost * n ^ (2 * n)` (equivalently
`E_{(L, _) ∈ runDS}[|fixedA(L)| + |fixedB(L)|] ≤ 35 * π.ccCost`). -/
theorem myz25_lemma15_avg_fixed_le {n : Nat} (hn : 2 ≤ n)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool) :
    (dsLeafFixedWeightSum (dsInitState (by omega)) π : ℝ) ≤
      35 * (π.ccCost : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) := by
  have hpot := dsBuild_potential_sum_le hn π (dsInitState (by omega)) (dsRectInv_init (by omega))
  have hinit := (dsPotential_init hn).2
  have hweight : (dsInitState (by omega : 0 < n)).X.length *
      (dsInitState (by omega : 0 < n)).Y.length = n ^ (2 * n) := by
    dsimp only [dsInitState]
    rw [allXDom_length, ← Nat.pow_add, Nat.two_mul]
  have hr_init : (((@dsInitState n (by omega : 0 < n)).X.length *
      (@dsInitState n (by omega : 0 < n)).Y.length : Nat) : ℝ) *
      (dsPotential (@dsInitState n (by omega)) + 35 * (π.ccCost : ℝ)) =
      35 * (π.ccCost : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) := by
    rw [hweight, hinit]; ring
  have hleaf_inv := dsBuild_leaves_rectInv π (dsInitState (by omega)) (dsRectInv_init (by omega))
  have hlower : (dsLeafFixedWeightSum (dsInitState (by omega)) π : ℝ) ≤
      dsLeafPotentialSum (runDS (by omega) π) := by
    dsimp only [dsLeafFixedWeightSum, dsLeafPotentialSum, runDS]
    rw [sum_map_nat_cast]
    refine sum_map_le_of_le_real _ _ _ fun lo hlo => ?_
    have hd := dsDeficiency_nonneg hn (hleaf_inv lo hlo)
    have hdp : ((lo.1.fixedA.length + lo.1.fixedB.length : Nat) : ℝ) ≤ dsPotential lo.1 := by
      dsimp only [dsPotential]; linarith
    have hw0 : (0 : ℝ) ≤ ((lo.1.X.length * lo.1.Y.length : Nat) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hdp hw0
    rw [Nat.cast_mul]
    linarith
  exact hlower.trans (hpot.trans_eq hr_init)

/-! ## Section 4: Distributional & Randomized Lower Bounds (`Theorem 2` & `Corollary 3`) -/

private theorem acc_div_elim {n k cc : Nat} (hn : n = 2 ∨ 4 ≤ n) (hk : 2 ≤ k)
    (hacc_r : (2 : ℝ) / 3 * ((n ^ (2 * n) : Nat) : ℝ) ≤
      (81 / 125 : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) +
        (27 / 25 : ℝ) / (n : ℝ) * ((k - 1 : Nat) : ℝ) * (35 * (cc : ℝ) * ((n ^ (2 * n) : Nat) : ℝ))) :
    (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (cc : ℝ) := by
  have hn0 : 0 < n := by rcases hn with rfl | h4 <;> omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hn2n_pos : (0 : ℝ) < ((n ^ (2 * n) : Nat) : ℝ) := by exact_mod_cast Nat.pow_pos hn0
  have hk1_pos : (0 : ℝ) < ((k - 1 : Nat) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  have hfactor : (81 / 125 : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) +
      (27 / 25 : ℝ) / (n : ℝ) * ((k - 1 : Nat) : ℝ) * (35 * (cc : ℝ) * ((n ^ (2 * n) : Nat) : ℝ)) =
      ((81 / 125 : ℝ) + ((27 / 25 : ℝ) * 35) * ((k - 1 : Nat) : ℝ) * (cc : ℝ) / (n : ℝ)) *
        ((n ^ (2 * n) : Nat) : ℝ) := by ring
  rw [hfactor] at hacc_r
  have hunit := le_of_mul_le_mul_right hacc_r hn2n_pos
  have hmuln := mul_le_mul_of_nonneg_right hunit hnpos.le
  have hdivn : ((81 / 125 : ℝ) + ((27 / 25 : ℝ) * 35) * ((k - 1 : Nat) : ℝ) * (cc : ℝ) / (n : ℝ)) *
      (n : ℝ) =
      (81 / 125 : ℝ) * (n : ℝ) + (189 / 5 : ℝ) * (((k - 1 : Nat) : ℝ) * (cc : ℝ)) := by
    field_simp [hnpos.ne']
    ring
  rw [hdivn] at hmuln
  have hden : 0 < 2025 * ((k - 1 : Nat) : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  linarith

private theorem acc_div_elim_even {n k cc : Nat} (hn : n = 2 ∨ 4 ≤ n) (hk : 2 ≤ k)
    (hacc_r : (2 : ℝ) / 3 * ((n ^ (2 * n) : Nat) : ℝ) ≤
      (27 / 50 : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) +
        (27 / 25 : ℝ) / (n : ℝ) * ((k - 1 : Nat) : ℝ) * (35 * (cc : ℝ) * ((n ^ (2 * n) : Nat) : ℝ))) :
    (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (cc : ℝ) := by
  have hn0 : 0 < n := by rcases hn with rfl | h4 <;> omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hn2n_pos : (0 : ℝ) < ((n ^ (2 * n) : Nat) : ℝ) := by exact_mod_cast Nat.pow_pos hn0
  have hk1_pos : (0 : ℝ) < ((k - 1 : Nat) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  have hfactor : (27 / 50 : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) +
      (27 / 25 : ℝ) / (n : ℝ) * ((k - 1 : Nat) : ℝ) * (35 * (cc : ℝ) * ((n ^ (2 * n) : Nat) : ℝ)) =
      ((27 / 50 : ℝ) + ((27 / 25 : ℝ) * 35) * ((k - 1 : Nat) : ℝ) * (cc : ℝ) / (n : ℝ)) *
        ((n ^ (2 * n) : Nat) : ℝ) := by ring
  rw [hfactor] at hacc_r
  have hunit := le_of_mul_le_mul_right hacc_r hn2n_pos
  have hmuln := mul_le_mul_of_nonneg_right hunit hnpos.le
  have hdivn : ((27 / 50 : ℝ) + ((27 / 25 : ℝ) * 35) * ((k - 1 : Nat) : ℝ) * (cc : ℝ) / (n : ℝ)) *
      (n : ℝ) =
      (27 / 50 : ℝ) * (n : ℝ) + (189 / 5 : ℝ) * (((k - 1 : Nat) : ℝ) * (cc : ℝ)) := by
    field_simp [hnpos.ne']
    ring
  rw [hdivn] at hmuln
  rw [div_le_iff₀ hk1_pos]
  linarith

/-- **Theorem 2 (Uniform Distributional Lower Bound for Exact `(k - 1)`-Round Protocols):**
For `n = 2 ∨ 4 ≤ n` and `k ≥ 2`, any exact `(k - 1)`-round deterministic protocol `π` (`Alice`
speaks first) achieving uniform accuracy at least `2 / 3` on `PC_k` satisfies:
1. `n / (2025 * (k - 1)) ≤ π.ccCost` and `k - 1 ≤ π.ccCost`, hence
   `n / (4050 * (k - 1)) + (k - 1) / 2 ≤ π.ccCost`;
2. when `n` is even or `n = 2`, the tightened constant `(19 / 5670) > 1 / 300` holds:
   `(19 / 5670) * n / (k - 1) ≤ π.ccCost` and `(19 / 11340) * n / (k - 1) + (k - 1) / 2 ≤ π.ccCost`. -/
theorem myz25_thm2_uniform_distributional_lb_exact {n k : Nat} (hn : n = 2 ∨ 4 ≤ n) (hk : 2 ≤ k)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool)
    (hπ : HasExactRounds .alice (k - 1) π)
    (hacc : 2 * n ^ (2 * n) ≤
      3 * rectCount (fun x y => decide (π.eval x y == pcFn (by rcases hn with rfl | h4 <;> omega) k x y))
        (allXDom n n) (allXDom n n)) :
    (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (π.ccCost : ℝ) ∧
    (k - 1 ≤ π.ccCost) ∧
    (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) + ((k - 1 : Nat) : ℝ) / 2 ≤ (π.ccCost : ℝ) ∧
    ((n % 2 = 0 ∨ n = 2) →
      (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (π.ccCost : ℝ) ∧
      (19 / 11340 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) + ((k - 1 : Nat) : ℝ) / 2 ≤ (π.ccCost : ℝ)) := by
  have hn2 : 2 ≤ n := by rcases hn with rfl | h4 <;> omega
  have hlem12 := myz25_lemma12_accuracy_vs_fixed hn2 hk π hπ
  have hlem15 := myz25_lemma15_avg_fixed_le hn2 π
  have hm := myz25_parity_margin_le hn
  have hrnd := hasExactRounds_ccCost_ge .alice (k - 1) π hπ
  have hrnd_r : ((k - 1 : Nat) : ℝ) ≤ (π.ccCost : ℝ) := by exact_mod_cast hrnd
  have hcoeff0 : (0 : ℝ) ≤ (27 / 25 : ℝ) / (n : ℝ) * ((k - 1 : Nat) : ℝ) := by positivity
  have hacc_r : (2 : ℝ) / 3 * ((n ^ (2 * n) : Nat) : ℝ) ≤
      (rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y))
        (allXDom n n) (allXDom n n) : ℝ) := by
    have hnat_r : (2 : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) ≤
        3 * (rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y))
          (allXDom n n) (allXDom n n) : ℝ) := by exact_mod_cast hacc
    linarith
  have hn2n_pos : (0 : ℝ) ≤ ((n ^ (2 * n) : Nat) : ℝ) := Nat.cast_nonneg _
  have hbad_sub := mul_le_mul_of_nonneg_left hlem15 hcoeff0
  have huniv_acc : (2 : ℝ) / 3 * ((n ^ (2 * n) : Nat) : ℝ) ≤
      (81 / 125 : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) +
        (27 / 25 : ℝ) / (n : ℝ) * ((k - 1 : Nat) : ℝ) *
          (35 * (π.ccCost : ℝ) * ((n ^ (2 * n) : Nat) : ℝ)) := by
    have hm1 := mul_le_mul_of_nonneg_right hm.1 hn2n_pos
    linarith
  have huniv := acc_div_elim hn hk huniv_acc
  have hcomb : (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) + ((k - 1 : Nat) : ℝ) / 2 ≤
      (π.ccCost : ℝ) := by
    have hhalf : (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) =
        ((n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ))) / 2 := by ring
    rw [hhalf]
    linarith
  refine ⟨huniv, hrnd, hcomb, fun hev => ?_⟩
  have hev_acc : (2 : ℝ) / 3 * ((n ^ (2 * n) : Nat) : ℝ) ≤
      (27 / 50 : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) +
        (27 / 25 : ℝ) / (n : ℝ) * ((k - 1 : Nat) : ℝ) *
          (35 * (π.ccCost : ℝ) * ((n ^ (2 * n) : Nat) : ℝ)) := by
    have hm2 := mul_le_mul_of_nonneg_right (hm.2 hev) hn2n_pos
    linarith
  have hev_lb := acc_div_elim_even hn hk hev_acc
  have hev_comb : (19 / 11340 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) + ((k - 1 : Nat) : ℝ) / 2 ≤
      (π.ccCost : ℝ) := by
    have hhalf : (19 / 11340 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) =
        ((19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ)) / 2 := by ring
    rw [hhalf]
    linarith
  exact ⟨hev_lb, hev_comb⟩

/-- **Theorem 2 (`≤ k - 1` Rounds via Exact-Round Padding):**
For `n = 2 ∨ 4 ≤ n`, `k ≥ 2`, and any deterministic protocol `π` with `roundsUsed .alice π ≤ k - 1`
and uniform accuracy `≥ 2 / 3` on `PC_k`, padding `π` via `padToExactRounds .alice (k - 1) π`
yields `(n : ℝ) / (2025 * (k - 1)) ≤ π.ccCost + (k - 1)` (tightened to `(19 / 5670) * n / (k - 1)`
when `n` is even or `n = 2`). Note `pc20_n3_oneRound_fiveBit_counterexample` shows that `+(k - 1)`
cannot be replaced by `k - 1 ≤ π.ccCost` when `roundsUsed ≤ k - 1` allows fewer rounds. -/
theorem myz25_thm2_uniform_distributional_lb_at_most {n k : Nat} (hn : n = 2 ∨ 4 ≤ n) (hk : 2 ≤ k)
    (π : DetCommProtocol (XDom n n) (XDom n n) Bool)
    (hrnd : roundsUsed .alice π ≤ k - 1)
    (hacc : 2 * n ^ (2 * n) ≤
      3 * rectCount (fun x y => decide (π.eval x y == pcFn (by rcases hn with rfl | h4 <;> omega) k x y))
        (allXDom n n) (allXDom n n)) :
    (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (π.ccCost : ℝ) + ((k - 1 : Nat) : ℝ) ∧
    (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) ≤ max (π.ccCost : ℝ) ((k - 1 : Nat) : ℝ) ∧
    ((n % 2 = 0 ∨ n = 2) →
      (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (π.ccCost : ℝ) + ((k - 1 : Nat) : ℝ)) := by
  let π' := padToExactRounds .alice (k - 1) π
  have hex : HasExactRounds .alice (k - 1) π' := padToExactRounds_exactRounds .alice (k - 1) π hrnd
  have hcc : π'.ccCost ≤ π.ccCost + (k - 1) := padToExactRounds_ccCost_le .alice (k - 1) π
  have hacc' : 2 * n ^ (2 * n) ≤
      3 * rectCount (fun x y => decide (π'.eval x y == pcFn (by rcases hn with rfl | h4 <;> omega) k x y))
        (allXDom n n) (allXDom n n) := by
    have hcongr : rectCount (fun x y => decide (π'.eval x y == pcFn (by omega) k x y))
        (allXDom n n) (allXDom n n) =
        rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y))
          (allXDom n n) (allXDom n n) := by
      refine rectCount_congr_mem fun x _ y _ => ?_
      rw [padToExactRounds_eval]
    rwa [hcongr]
  have hthm := myz25_thm2_uniform_distributional_lb_exact hn hk π' hex hacc'
  have hcc_r : (π'.ccCost : ℝ) ≤ (π.ccCost : ℝ) + ((k - 1 : Nat) : ℝ) := by exact_mod_cast hcc
  have hmax : (π.ccCost : ℝ) + ((k - 1 : Nat) : ℝ) ≤ 2 * max (π.ccCost : ℝ) ((k - 1 : Nat) : ℝ) := by
    linarith [le_max_left (π.ccCost : ℝ) ((k - 1 : Nat) : ℝ),
      le_max_right (π.ccCost : ℝ) ((k - 1 : Nat) : ℝ)]
  refine ⟨hthm.1.trans hcc_r, ?_, fun hev => (hthm.2.2.2 hev).1.trans hcc_r⟩
  have hdiv : (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) =
      ((n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ))) / 2 := by ring
  rw [hdiv]
  linarith [hthm.1.trans hcc_r]

private theorem finset_sum_rectCount_row_eq {n R : Nat} (k : Nat) (hn : 0 < n)
    (prot : Fin R → DetCommProtocol (XDom n n) (XDom n n) Bool) (x : XDom n n) :
    ∀ Y : List (XDom n n),
      (∑ r : Fin R, (Y.filter fun y => decide ((prot r).eval x y == pcFn hn k x y)).length) =
        (Y.map fun y => countFin (fun r => decide ((prot r).eval x y == pcFn hn k x y))).sum
  | [] => by simp
  | y :: ys => by
      have ihy := finset_sum_rectCount_row_eq k hn prot x ys
      have hc : countFin (fun r => decide ((prot r).eval x y == pcFn hn k x y)) =
          ∑ r : Fin R, if decide ((prot r).eval x y == pcFn hn k x y) = true then 1 else 0 := by
        classical
        dsimp only [countFin]
        exact Finset.card_filter _ _
      have hhead : (∑ r : Fin R, ((y :: ys).filter fun y' =>
          decide ((prot r).eval x y' == pcFn hn k x y')).length) =
          countFin (fun r => decide ((prot r).eval x y == pcFn hn k x y)) +
            ∑ r : Fin R, (ys.filter fun y' =>
              decide ((prot r).eval x y' == pcFn hn k x y')).length := by
        rw [hc, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [List.filter_cons]
        cases hbr : decide ((prot r).eval x y == pcFn hn k x y)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        · simp only [↓reduceIte, List.length_cons]; omega
      simp only [List.map_cons, List.sum_cons]
      rw [hhead, ihy]

private theorem finset_sum_rectCount_eq {n R : Nat} (k : Nat) (hn : 0 < n)
    (prot : Fin R → DetCommProtocol (XDom n n) (XDom n n) Bool) :
    ∀ X Y : List (XDom n n),
      (∑ r : Fin R, rectCount (fun x y => decide ((prot r).eval x y == pcFn hn k x y)) X Y) =
        (X.map fun x => (Y.map fun y =>
          countFin (fun r => decide ((prot r).eval x y == pcFn hn k x y))).sum).sum
  | [], Y => by simp [rectCount]
  | x :: xs, Y => by
      have ih := finset_sum_rectCount_eq k hn prot xs Y
      have hY := finset_sum_rectCount_row_eq k hn prot x Y
      simp only [rectCount, List.map_cons, List.sum_cons] at ih ⊢
      rw [Finset.sum_add_distrib, hY, ih]

private theorem finset_sum_weighted_rectCount_row_eq {n R : Nat} (k : Nat) (hn : 0 < n)
    (w : Fin R → ℝ) (prot : Fin R → DetCommProtocol (XDom n n) (XDom n n) Bool) (x : XDom n n) :
    ∀ Y : List (XDom n n),
      (∑ r : Fin R, w r * ((Y.filter fun y =>
          decide ((prot r).eval x y == pcFn hn k x y)).length : ℝ)) =
        (Y.map fun y => ∑ r : Fin R, if (prot r).eval x y = pcFn hn k x y then w r else 0).sum
  | [] => by simp
  | y :: ys => by
      have ihy := finset_sum_weighted_rectCount_row_eq k hn w prot x ys
      have hhead : (∑ r : Fin R, w r * (((y :: ys).filter fun y' =>
            decide ((prot r).eval x y' == pcFn hn k x y')).length : ℝ)) =
          (∑ r : Fin R, if (prot r).eval x y = pcFn hn k x y then w r else 0) +
            (∑ r : Fin R, w r * ((ys.filter fun y' =>
              decide ((prot r).eval x y' == pcFn hn k x y')).length : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [List.filter_cons]
        by_cases he : (prot r).eval x y = pcFn hn k x y
        · have hb : decide ((prot r).eval x y == pcFn hn k x y) = true :=
            decide_eq_true (beq_iff_eq.mpr he)
          rw [hb]
          simp only [↓reduceIte, he, List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
        · have hb : decide ((prot r).eval x y == pcFn hn k x y) = false :=
            decide_eq_false (fun h => he (eq_of_beq h))
          rw [hb]
          simp only [Bool.false_eq_true, ↓reduceIte, he]
          ring
      simp only [List.map_cons, List.sum_cons]
      rw [hhead, ihy]

private theorem finset_sum_weighted_rectCount_eq {n R : Nat} (k : Nat) (hn : 0 < n)
    (w : Fin R → ℝ) (prot : Fin R → DetCommProtocol (XDom n n) (XDom n n) Bool) :
    ∀ X Y : List (XDom n n),
      (∑ r : Fin R, w r * (rectCount (fun x y => decide ((prot r).eval x y == pcFn hn k x y)) X Y : ℝ)) =
        (X.map fun x => (Y.map fun y =>
          ∑ r : Fin R, if (prot r).eval x y = pcFn hn k x y then w r else 0).sum).sum
  | [], Y => by simp [rectCount]
  | x :: xs, Y => by
      have ih := finset_sum_weighted_rectCount_eq k hn w prot xs Y
      have hY := finset_sum_weighted_rectCount_row_eq k hn w prot x Y
      have hsplit : (∑ r : Fin R, w r * (((Y.filter fun y =>
            decide ((prot r).eval x y == pcFn hn k x y)).length +
            rectCount (fun x' y => decide ((prot r).eval x' y == pcFn hn k x' y)) xs Y : Nat) : ℝ)) =
          ∑ r : Fin R, (w r * ((Y.filter fun y =>
              decide ((prot r).eval x y == pcFn hn k x y)).length : ℝ) +
            w r * (rectCount (fun x' y => decide ((prot r).eval x' y == pcFn hn k x' y)) xs Y : ℝ)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.cast_add]; ring
      dsimp only [rectCount] at ih hsplit ⊢
      simp only [List.map_cons, List.sum_cons] at ih hsplit ⊢
      rw [hsplit, Finset.sum_add_distrib, hY, ih]

private theorem sum_map_const_mul_nat {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_sum_ge_const_mul {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ l, c ≤ f x) : l.length * c ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
      have ha := h a List.mem_cons_self
      have has := ih fun x hx => h x (List.mem_cons_of_mem a hx)
      omega

private theorem list_sum_ge_const_mul_real {α : Type} (l : List α) (f : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ l, c ≤ f x) : (l.length : ℝ) * c ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      have ha := h a List.mem_cons_self
      have has := ih fun x hx => h x (List.mem_cons_of_mem a hx)
      linarith

/-- **Corollary 3 (Weighted Mixture / Yao Minimax Lower Bound for Pointer Chasing):**
For `n = 2 ∨ 4 ≤ n`, `k ≥ 2`, and any finite probability distribution `w : Fin R → ℝ` (`w ≥ 0`,
`∑ w = 1`) over exact `(k - 1)`-round protocols `prot r` of cost `≤ C` with error `≤ 1 / 3` on every
input, Yao's minimax principle gives `n / (4050 * (k - 1)) + (k - 1) / 2 ≤ C` (and `19 / 5670`
when `n` is even or `n = 2`). -/
theorem myz25_cor3_randomized_pc_lb_weighted {n k R C : Nat} (hn : n = 2 ∨ 4 ≤ n) (hk : 2 ≤ k)
    (w : Fin R → ℝ) (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r : Fin R, w r = 1)
    (prot : Fin R → DetCommProtocol (XDom n n) (XDom n n) Bool)
    (hcost : ∀ r, (prot r).ccCost ≤ C)
    (hrounds : ∀ r, HasExactRounds .alice (k - 1) (prot r))
    (hcorr : ∀ x y : XDom n n,
      (2 : ℝ) / 3 ≤ ∑ r : Fin R, if (prot r).eval x y =
        pcFn (by rcases hn with rfl | h4 <;> omega) k x y then w r else 0) :
    (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (C : ℝ) ∧
    (k - 1 ≤ C) ∧
    (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) + ((k - 1 : Nat) : ℝ) / 2 ≤ (C : ℝ) ∧
    ((n % 2 = 0 ∨ n = 2) → (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (C : ℝ)) := by
  have hsum_eq := finset_sum_weighted_rectCount_eq k (by rcases hn with rfl | h4 <;> omega : 0 < n)
    w prot (allXDom n n) (allXDom n n)
  have hlow1 : ((allXDom n n).map fun x =>
      ((allXDom n n).map fun y =>
        ∑ r : Fin R, if (prot r).eval x y = pcFn (by omega) k x y then w r else 0).sum).sum ≥
      ((allXDom n n).length : ℝ) * (((allXDom n n).length : ℝ) * ((2 : ℝ) / 3)) := by
    refine list_sum_ge_const_mul_real (allXDom n n) _ _ fun x _ => ?_
    exact list_sum_ge_const_mul_real (allXDom n n) _ _ fun y _ => hcorr x y
  have hlen2 : ((allXDom n n).length : ℝ) * (((allXDom n n).length : ℝ) * ((2 : ℝ) / 3)) =
      (2 : ℝ) / 3 * ((n ^ (2 * n) : Nat) : ℝ) := by
    rw [allXDom_length,
      show ((n ^ n : Nat) : ℝ) * (((n ^ n : Nat) : ℝ) * ((2 : ℝ) / 3)) =
        (2 : ℝ) / 3 * ((n ^ n * n ^ n : Nat) : ℝ) by rw [Nat.cast_mul]; ring,
      ← Nat.pow_add, Nat.two_mul]
  rw [hlen2, ← hsum_eq] at hlow1
  have hexists : ∃ r₀ : Fin R, (2 : ℝ) / 3 * ((n ^ (2 * n) : Nat) : ℝ) ≤
      (rectCount (fun x y => decide ((prot r₀).eval x y == pcFn (by omega) k x y))
        (allXDom n n) (allXDom n n) : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt_all : ∀ r : Fin R, w r * (rectCount (fun x y => decide ((prot r).eval x y ==
        pcFn (by omega) k x y)) (allXDom n n) (allXDom n n) : ℝ) ≤
        w r * ((2 : ℝ) / 3 * ((n ^ (2 * n) : Nat) : ℝ)) :=
      fun r => mul_le_mul_of_nonneg_left (hnone r).le (hw_nonneg r)
    have hstrict_pos : ∃ r₁ : Fin R, 0 < w r₁ := by
      by_contra hno
      push Not at hno
      have h0 : ∑ r : Fin R, w r = 0 := Finset.sum_eq_zero fun r _ => le_antisymm (hno r) (hw_nonneg r)
      rw [h0] at hw_sum
      norm_num at hw_sum
    obtain ⟨r₁, hr1⟩ := hstrict_pos
    have hlt_one : w r₁ * (rectCount (fun x y => decide ((prot r₁).eval x y ==
        pcFn (by omega) k x y)) (allXDom n n) (allXDom n n) : ℝ) <
        w r₁ * ((2 : ℝ) / 3 * ((n ^ (2 * n) : Nat) : ℝ)) :=
      mul_lt_mul_of_pos_left (hnone r₁) hr1
    have hsum_lt := Finset.sum_lt_sum (fun r _ => hlt_all r) ⟨r₁, Finset.mem_univ r₁, hlt_one⟩
    rw [← Finset.sum_mul, hw_sum, one_mul] at hsum_lt
    linarith
  obtain ⟨r₀, hr0⟩ := hexists
  have hacc_nat : 2 * n ^ (2 * n) ≤ 3 * rectCount (fun x y => decide ((prot r₀).eval x y ==
      pcFn (by omega) k x y)) (allXDom n n) (allXDom n n) := by
    by_contra hlt
    have hgt : 3 * rectCount (fun x y => decide ((prot r₀).eval x y == pcFn (by omega) k x y))
        (allXDom n n) (allXDom n n) < 2 * n ^ (2 * n) := by omega
    have hgt_r : (3 : ℝ) * (rectCount (fun x y => decide ((prot r₀).eval x y ==
        pcFn (by omega) k x y)) (allXDom n n) (allXDom n n) : ℝ) <
        2 * ((n ^ (2 * n) : Nat) : ℝ) := by exact_mod_cast hgt
    linarith
  have hthm := myz25_thm2_uniform_distributional_lb_exact hn hk (prot r₀) (hrounds r₀) hacc_nat
  have hc_r : ((prot r₀).ccCost : ℝ) ≤ (C : ℝ) := by exact_mod_cast hcost r₀
  exact ⟨hthm.1.trans hc_r, Nat.le_trans hthm.2.1 (hcost r₀), hthm.2.2.1.trans hc_r,
    fun hev => (hthm.2.2.2 hev).1.trans hc_r⟩

/-- **Corollary 3 (Public-Coin Randomized Lower Bound for `PC_k` via `PubRandProtocol`):**
For `n = 2 ∨ 4 ≤ n`, `k ≥ 2`, and any `PubRandProtocol` `π` solving `PC_k` with error `≤ 1 / 3`
(`HasBPPCost` correctness criterion):
1. if every coin branch executes exact `(k - 1)` rounds starting at Alice, then
   `n / (4050 * (k - 1)) + (k - 1) / 2 ≤ π.cost` (and `(19 / 5670) * n / (k - 1) ≤ π.cost`
   when `n` is even or `n = 2`);
2. if every coin branch uses at most `k - 1` rounds starting at Alice (`roundsUsed .alice ≤ k - 1`),
   then `n / (2025 * (k - 1)) ≤ π.cost + (k - 1)`. -/
theorem myz25_cor3_randomized_pc_lb {n k : Nat} (hn : n = 2 ∨ 4 ≤ n) (hk : 2 ≤ k)
    (π : PubRandProtocol (XDom n n) (XDom n n) Bool)
    (herr : ∀ x y : XDom n n,
      3 * countFin (fun r => (π.prot r).eval x y != pcFn (by rcases hn with rfl | h4 <;> omega) k x y) ≤
        π.R) :
    ((∀ r, HasExactRounds .alice (k - 1) (π.prot r)) →
      (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (π.cost : ℝ) ∧
      (k - 1 ≤ π.cost) ∧
      (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) + ((k - 1 : Nat) : ℝ) / 2 ≤ (π.cost : ℝ) ∧
      ((n % 2 = 0 ∨ n = 2) →
        (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (π.cost : ℝ))) ∧
    ((∀ r, roundsUsed .alice (π.prot r) ≤ k - 1) →
      (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (π.cost : ℝ) + ((k - 1 : Nat) : ℝ) ∧
      ((n % 2 = 0 ∨ n = 2) →
        (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (π.cost : ℝ) + ((k - 1 : Nat) : ℝ))) := by
  have hhn : 0 < n := by rcases hn with rfl | h4 <;> omega
  have hgood_xy : ∀ x y : XDom n n,
      2 * π.R ≤ 3 * countFin (fun r => decide ((π.prot r).eval x y == pcFn hhn k x y)) := by
    intro x y
    have hcomp := countFin_add_countFin_not
      (fun r => decide ((π.prot r).eval x y == pcFn hhn k x y))
    have hneg_eq : countFin (fun r => !decide ((π.prot r).eval x y == pcFn hhn k x y)) =
        countFin (fun r => (π.prot r).eval x y != pcFn hhn k x y) := by
      dsimp only [countFin]
      congr 2
      funext r
      cases (π.prot r).eval x y <;> cases pcFn hhn k x y <;> rfl
    have he := herr x y
    rw [hneg_eq] at hcomp
    omega
  have hsum_eq := finset_sum_rectCount_eq k hhn π.prot (allXDom n n) (allXDom n n)
  have hlow : (allXDom n n).length * ((allXDom n n).length * (2 * π.R)) ≤
      3 * ((allXDom n n).map fun x => ((allXDom n n).map fun y =>
        countFin (fun r => decide ((π.prot r).eval x y == pcFn hhn k x y))).sum).sum := by
    have hinner : ∀ x ∈ allXDom n n, (allXDom n n).length * (2 * π.R) ≤
        3 * ((allXDom n n).map fun y =>
          countFin (fun r => decide ((π.prot r).eval x y == pcFn hhn k x y))).sum := by
      intro x _
      have h2 := list_sum_ge_const_mul (allXDom n n)
        (fun y => 3 * countFin (fun r => decide ((π.prot r).eval x y == pcFn hhn k x y)))
        (2 * π.R) fun y _ => hgood_xy x y
      rwa [sum_map_const_mul_nat] at h2
    have houter := list_sum_ge_const_mul (allXDom n n)
      (fun x => 3 * ((allXDom n n).map fun y =>
        countFin (fun r => decide ((π.prot r).eval x y == pcFn hhn k x y))).sum)
      ((allXDom n n).length * (2 * π.R)) hinner
    rwa [sum_map_const_mul_nat] at houter
  rw [← hsum_eq, allXDom_length] at hlow
  have hmul_lhs : n ^ n * (n ^ n * (2 * π.R)) = π.R * (2 * n ^ (2 * n)) := by
    have h2 : n ^ n * n ^ n = n ^ (2 * n) := by rw [← Nat.pow_add, Nat.two_mul]
    calc n ^ n * (n ^ n * (2 * π.R)) = (n ^ n * n ^ n) * (2 * π.R) := by ac_rfl
      _ = n ^ (2 * n) * (2 * π.R) := by rw [h2]
      _ = π.R * (2 * n ^ (2 * n)) := by ac_rfl
  have hmul_rhs : 3 * ∑ r : Fin π.R,
      rectCount (fun x y => decide ((π.prot r).eval x y == pcFn hhn k x y))
        (allXDom n n) (allXDom n n) =
      ∑ r : Fin π.R, 3 * rectCount (fun x y => decide ((π.prot r).eval x y == pcFn hhn k x y))
        (allXDom n n) (allXDom n n) := by
    rw [Finset.mul_sum]
  rw [hmul_lhs, hmul_rhs] at hlow
  have hR_sum : π.R * (2 * n ^ (2 * n)) = ∑ _ : Fin π.R, (2 * n ^ (2 * n)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hR_sum] at hlow
  have hexists : ∃ r₀ : Fin π.R, 2 * n ^ (2 * n) ≤
      3 * rectCount (fun x y => decide ((π.prot r₀).eval x y == pcFn hhn k x y))
        (allXDom n n) (allXDom n n) := by
    by_contra hnone
    push Not at hnone
    have hr0_mem : (⟨0, π.hR⟩ : Fin π.R) ∈ Finset.univ := Finset.mem_univ _
    have hsum_lt : (∑ r : Fin π.R,
        3 * rectCount (fun x y => decide ((π.prot r).eval x y == pcFn hhn k x y))
          (allXDom n n) (allXDom n n)) < ∑ _ : Fin π.R, (2 * n ^ (2 * n)) :=
      Finset.sum_lt_sum (fun r _ => (hnone r).le) ⟨⟨0, π.hR⟩, hr0_mem, hnone _⟩
    omega
  obtain ⟨r₀, hr0⟩ := hexists
  refine ⟨fun hex => ?_, fun hrnd => ?_⟩
  · have hthm := myz25_thm2_uniform_distributional_lb_exact hn hk (π.prot r₀) (hex r₀) hr0
    have hcost_r : ((π.prot r₀).ccCost : ℝ) ≤ (π.cost : ℝ) := by exact_mod_cast π.cost_le r₀
    exact ⟨hthm.1.trans hcost_r, Nat.le_trans hthm.2.1 (π.cost_le r₀), hthm.2.2.1.trans hcost_r,
      fun hev => (hthm.2.2.2 hev).1.trans hcost_r⟩
  · have hthm := myz25_thm2_uniform_distributional_lb_at_most hn hk (π.prot r₀) (hrnd r₀) hr0
    have hcost_r : ((π.prot r₀).ccCost : ℝ) + ((k - 1 : Nat) : ℝ) ≤
        (π.cost : ℝ) + ((k - 1 : Nat) : ℝ) := by
      have hc : ((π.prot r₀).ccCost : ℝ) ≤ (π.cost : ℝ) := by exact_mod_cast π.cost_le r₀
      linarith
    exact ⟨hthm.1.trans hcost_r, fun hev => (hthm.2.2 hev).trans hcost_r⟩

end PNP.MYZ25GadgetlessLiftingTheorem
