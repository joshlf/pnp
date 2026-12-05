/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lutz92SpaceBoundedMeasureAndCircuitCore

/-!
# Lutz (1992) Borel–Cantelli Circuit Martingales and `WordProg` Realizations

This module builds the exact slice martingales, the exponential Borel–Cantelli sum martingale,
and their bit-charged `WordProg` realizations for Jack H. Lutz (1992),
*"Almost everywhere high nonuniform complexity"*, *Journal of Computer and System Sciences*
**44**(2):220–258 (`doi:10.1016/0022-0000(92)90020-j`; preliminary version in *4th IEEE SCT '89*,
pp. 37–53, `doi:10.1109/sct.1989.41813`).

## Contents

1. **Exact Slice Martingales and Exponential Borel–Cantelli Sum (`Section 1`):**
   - Exact prefix-matching count `sliceMatchCount n s u` over all `circuitCodeBound n s` circuit
     codes, proving exact additive bit-splitting (`sliceMatchCount_split`).
   - Exact length-`n` martingale `sliceMartingale n s w` and its exact finite-closed-form
     infinite sum `bcMartingale s w = (∑_{k=0}^K 2^{-(k+1)} d_k(w)) + 2^{-(K+1)}` (`K = sliceOf |w|`),
     proving exact conservation (`bcMartingale_isMartingale`) and super-exponential gain
     `≥ 2^{2^{n-2} - (n+1)}` on every hitting slice `n ≥ 5` (`bcMartingale_succeeds_on_ioSize`).
2. **Concrete `WordProg` Realization (`Section 2`):**
   - Compiles `circuitCodeBound`, `evalCircuitCode`, `matchesPrefix`, `sliceMatchCount`, and
     `bcMartingale` into explicit first-order `WordProg`s with proved `EvalBound` / `ComputesRat`
     correctness.
   - Proves `PSPACEMartingale (bcMartingale (fun n => (p * 2 ^ n) / (q * n)))` (polynomial workspace
     in prefix length `|w|`) and `p2Martingale (bcMartingale (fun n => c * (n + 1) ^ k))`
     (quasipolynomial time `2^{O((log |w|)^{2k+2})}`).

The greedy martingale-avoidance adversary, measure conservation, explicit `ESPACE` witness, and
Lupanov critical-threshold dichotomy build directly on this module in
`PNP.Lutz92ExplicitAEWitnessCore`.
-/

set_option autoImplicit false

namespace PNP.Lutz92AEHighCircuitMeasureCore

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff)
open PNP.Lutz92SpaceBoundedMeasureAndCircuitCore

/-! ## Section 1: Exact Slice Martingales and Exponential Borel–Cantelli Sum -/

/-- Boolean check whether circuit code `code` (on `n` inputs, `s` gates) agrees with prefix `u`
on the first `u.length` length-`n` inputs `natToWord (sliceStart n + i)`. -/
def matchesPrefix (n s code : Nat) (u : Prefix) : Bool :=
  (List.range u.length).all fun i =>
    evalCircuitCode n s code (natToWord (sliceStart n + i)) == u.getD i false

/-- On the empty prefix, every circuit code matches. -/
@[simp] theorem matchesPrefix_nil (n s code : Nat) : matchesPrefix n s code [] = true := rfl

/-- Appending one bit `b` to `u` refines `matchesPrefix` by checking position `u.length`. -/
theorem matchesPrefix_append_singleton (n s code : Nat) (u : Prefix) (b : Bool) :
    matchesPrefix n s code (u ++ [b]) =
      (matchesPrefix n s code u &&
        (evalCircuitCode n s code (natToWord (sliceStart n + u.length)) == b)) := by
  unfold matchesPrefix
  rw [List.length_append, List.length_singleton, List.range_succ, List.all_append]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  congr 1
  · rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor <;> intro h i hi
    · have hlt : i < u.length := List.mem_range.mp hi
      have hi' := h i hi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hi'
    · have hlt : i < u.length := List.mem_range.mp hi
      have hi' := h i hi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hi'
  · simp [List.getD_eq_getElem?_getD]

/-- Exact count of circuit codes `code < circuitCodeBound n s` consistent with slice prefix `u`. -/
def sliceMatchCount (n s : Nat) (u : Prefix) : Nat :=
  ((List.range (circuitCodeBound n s)).filter fun code => matchesPrefix n s code u).length

/-- On the empty slice prefix, all `circuitCodeBound n s` codes match. -/
theorem sliceMatchCount_nil (n s : Nat) :
    sliceMatchCount n s [] = circuitCodeBound n s := by
  simp [sliceMatchCount]

/-- `sliceMatchCount n s u` never exceeds `circuitCodeBound n s`. -/
theorem sliceMatchCount_le_bound (n s : Nat) (u : Prefix) :
    sliceMatchCount n s u ≤ circuitCodeBound n s := by
  unfold sliceMatchCount
  exact le_trans (List.length_filter_le _ _) (by simp)

private theorem filter_split_bool {α : Type} (p q : α → Bool) :
    ∀ xs : List α,
      (xs.filter fun x => p x && (q x == false)).length +
      (xs.filter fun x => p x && (q x == true)).length =
      (xs.filter p).length
  | [] => rfl
  | x :: xs => by
      have ih := filter_split_bool p q xs
      simp only [List.filter_cons]
      cases hpx : p x <;> cases hqx : q x
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte,
          show (false == true) = false from rfl, Bool.false_eq_true, List.length_cons]
        omega
      · simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte,
          show (true == false) = false from rfl, Bool.false_eq_true, List.length_cons]
        omega

/-- Exact additive bit-splitting of `sliceMatchCount`. -/
theorem sliceMatchCount_split (n s : Nat) (u : Prefix) :
    sliceMatchCount n s (u ++ [false]) + sliceMatchCount n s (u ++ [true]) =
      sliceMatchCount n s u := by
  unfold sliceMatchCount
  have hf : (fun code => matchesPrefix n s code (u ++ [false])) =
      (fun code => matchesPrefix n s code u &&
        (evalCircuitCode n s code (natToWord (sliceStart n + u.length)) == false)) := by
    funext code; exact matchesPrefix_append_singleton n s code u false
  have ht : (fun code => matchesPrefix n s code (u ++ [true])) =
      (fun code => matchesPrefix n s code u &&
        (evalCircuitCode n s code (natToWord (sliceStart n + u.length)) == true)) := by
    funext code; exact matchesPrefix_append_singleton n s code u true
  rw [hf, ht]
  exact filter_split_bool _ _ _

/-- If `T` has a `PureCircuit` of size `≤ s` (with `0 < n + s`), then at least one code matches `T`. -/
theorem sliceMatchCount_pos_of_isCircuitSizeAtMost {n s : Nat} {T : Word}
    (hns : 0 < n + s) (h : IsCircuitSizeAtMost n s T) :
    1 ≤ sliceMatchCount n s T := by
  obtain ⟨code, hcode, htab⟩ := exists_code_of_isCircuitSizeAtMost hns h
  have hmatch : matchesPrefix n s code T = true := by
    unfold matchesPrefix
    rw [List.all_eq_true]
    intro i hi
    have hi' : i < T.length := List.mem_range.mp hi
    have hTlen : T.length = 2 ^ n := by rw [← htab, circuitCodeTable_length]
    have hi2 : i < 2 ^ n := hTlen ▸ hi'
    rw [natToWord_sliceStart_add_eq_wordsOfLen n i hi2]
    have hget : T.getD i false = evalCircuitCode n s code
        (GetElem.getElem (wordsOfLen n) i (by rw [wordsOfLen_length]; exact hi2)) := by
      rw [← htab]
      simp [circuitCodeTable, List.getD_eq_getElem?_getD, wordsOfLen_length, hi2]
    rw [hget]
    exact beq_self_eq_true _
  unfold sliceMatchCount
  have hmem : code ∈ (List.range (circuitCodeBound n s)).filter
      (fun c => matchesPrefix n s c T) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hcode, hmatch⟩
  exact List.length_pos_of_mem hmem

/-- Extract the prefix of slice `n` revealed by a global characteristic prefix `w`. -/
def slicePrefix (n : Nat) (w : Prefix) : Prefix :=
  (w.take (sliceEnd n)).drop (sliceStart n)

/-- Length of `slicePrefix n w` is at most `2 ^ n`. -/
theorem slicePrefix_length_le (n : Nat) (w : Prefix) : (slicePrefix n w).length ≤ 2 ^ n := by
  unfold slicePrefix
  rw [List.length_drop]
  have h1 : (w.take (sliceEnd n)).length ≤ sliceEnd n := by simp [List.length_take]
  have h2 := sliceEnd_sub_sliceStart n
  omega

/-- Before `sliceStart n`, `slicePrefix n w` is empty. -/
theorem slicePrefix_eq_nil_of_le {n : Nat} {w : Prefix} (hw : w.length ≤ sliceStart n) :
    slicePrefix n w = [] := by
  unfold slicePrefix
  rw [List.drop_eq_nil_iff]
  simp only [List.length_take]
  omega

/-- Inside slice `n` (`sliceStart n ≤ w.length < sliceEnd n`), appending `b` extends `slicePrefix` by `b`. -/
theorem slicePrefix_append_mid {n : Nat} {w : Prefix} (hlo : sliceStart n ≤ w.length)
    (hhi : w.length < sliceEnd n) (b : Bool) :
    slicePrefix n (w ++ [b]) = slicePrefix n w ++ [b] := by
  unfold slicePrefix
  have ht1 : (w ++ [b]).take (sliceEnd n) = w ++ [b] :=
    List.take_of_length_le (by simp; omega)
  have ht2 : w.take (sliceEnd n) = w := List.take_of_length_le (by omega)
  rw [ht1, ht2, List.drop_append_of_le_length hlo]

/-- Past `sliceEnd n`, appending `b` leaves `slicePrefix n` unchanged. -/
theorem slicePrefix_append_after {n : Nat} {w : Prefix} (hge : sliceEnd n ≤ w.length) (b : Bool) :
    slicePrefix n (w ++ [b]) = slicePrefix n w := by
  unfold slicePrefix
  rw [List.take_append_of_le_length hge]

/-- On `charPrefix A (sliceEnd n)`, `slicePrefix n` recovers `sliceTable A n`. -/
theorem slicePrefix_charPrefix_sliceEnd (A : Lang) (n : Nat) :
    slicePrefix n (charPrefix A (sliceEnd n)) = sliceTable A n := by
  unfold slicePrefix
  rw [List.take_of_length_le (by simp), charPrefix_slice_drop]

/-- Exact rational martingale betting on slice `n` for circuits of size `≤ s`
(identically `1` for `n < 5`). -/
def sliceMartingale (n s : Nat) (w : Prefix) : ℚ :=
  if n < 5 then 1
  else
    let u := slicePrefix n w
    ((2 ^ u.length * sliceMatchCount n s u : Nat) : ℚ) / (circuitCodeBound n s : ℚ)

/-- `sliceMartingale n s w` is always nonnegative. -/
theorem sliceMartingale_nonneg (n s : Nat) (w : Prefix) : 0 ≤ sliceMartingale n s w := by
  unfold sliceMartingale
  split_ifs
  · norm_num
  · positivity

/-- Before slice `n` starts (`w.length ≤ sliceStart n`), `sliceMartingale n s w = 1`. -/
theorem sliceMartingale_before_start {n s : Nat} {w : Prefix} (hw : w.length ≤ sliceStart n) :
    sliceMartingale n s w = 1 := by
  unfold sliceMartingale
  split_ifs with h5
  · rfl
  · dsimp only
    rw [slicePrefix_eq_nil_of_le hw, List.length_nil, Nat.pow_zero, Nat.one_mul, sliceMatchCount_nil]
    have hpos : (circuitCodeBound n s : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (circuitCodeBound_pos n s (Or.inl (by omega))))
    exact div_self hpos

/-- `sliceMartingale n s` is an exact rational martingale for every `n` and `s`. -/
theorem sliceMartingale_isMartingale (n s : Nat) : IsMartingale (sliceMartingale n s) := by
  refine ⟨sliceMartingale_nonneg n s, fun w => ?_⟩
  by_cases h5 : n < 5
  · simp [sliceMartingale, h5]; ring
  · by_cases hlt : w.length < sliceStart n
    · rw [sliceMartingale_before_start (by omega : w.length ≤ sliceStart n),
        sliceMartingale_before_start (by simp; omega : (w ++ [false]).length ≤ sliceStart n),
        sliceMartingale_before_start (by simp; omega : (w ++ [true]).length ≤ sliceStart n)]
      ring
    · by_cases hmid : w.length < sliceEnd n
      · have hlo : sliceStart n ≤ w.length := by omega
        unfold sliceMartingale
        simp only [h5, ↓reduceIte]
        rw [slicePrefix_append_mid hlo hmid false, slicePrefix_append_mid hlo hmid true]
        set u := slicePrefix n w
        have hsplit := sliceMatchCount_split n s u
        simp only [List.length_append, List.length_singleton, Nat.pow_succ]
        rw [← add_div]
        have hnum :
            ((2 ^ u.length * 2 * sliceMatchCount n s (u ++ [false]) : Nat) : ℚ) +
            ((2 ^ u.length * 2 * sliceMatchCount n s (u ++ [true]) : Nat) : ℚ) =
            2 * ((2 ^ u.length * sliceMatchCount n s u : Nat) : ℚ) := by
          have hnat :
              2 ^ u.length * 2 * sliceMatchCount n s (u ++ [false]) +
              2 ^ u.length * 2 * sliceMatchCount n s (u ++ [true]) =
              2 * (2 ^ u.length * sliceMatchCount n s u) := by
            calc 2 ^ u.length * 2 * sliceMatchCount n s (u ++ [false]) +
                 2 ^ u.length * 2 * sliceMatchCount n s (u ++ [true])
                = 2 * (2 ^ u.length * (sliceMatchCount n s (u ++ [false]) +
                    sliceMatchCount n s (u ++ [true]))) := by ring
              _ = 2 * (2 ^ u.length * sliceMatchCount n s u) := by rw [hsplit]
          exact_mod_cast hnat
        rw [hnum, mul_div_assoc]
      · have hge : sliceEnd n ≤ w.length := by omega
        unfold sliceMartingale
        simp only [h5, ↓reduceIte]
        rw [slicePrefix_append_after hge false, slicePrefix_append_after hge true]
        ring

/-- Super-exponential gain of `sliceMartingale n s` on a hitting slice `n ≥ 5` with `s ≤ 2^n / (4*n)`. -/
theorem sliceMartingale_hit_ge {n s : Nat} {A : Lang}
    (hn : 5 ≤ n) (hs : s ≤ 2 ^ n / (4 * n))
    (hhit : IsCircuitSizeAtMost n s (sliceTable A n)) :
    ((2 ^ (2 ^ (n - 2)) : Nat) : ℚ) ≤ sliceMartingale n s (charPrefix A (sliceEnd n)) := by
  have h5 : ¬ n < 5 := by omega
  unfold sliceMartingale
  simp only [h5, ↓reduceIte, slicePrefix_charPrefix_sliceEnd, sliceTable_length]
  have hcnt : 1 ≤ sliceMatchCount n s (sliceTable A n) :=
    sliceMatchCount_pos_of_isCircuitSizeAtMost (by omega) hhit
  have hcb : circuitCodeBound n s ≤ 2 ^ (2 ^ n - 2 ^ (n - 2)) :=
    circuitCodeBound_le_two_pow_sub_quarter hn hs
  have hpos_cb : (0 : ℚ) < (circuitCodeBound n s : ℚ) :=
    Nat.cast_pos.mpr (circuitCodeBound_pos n s (Or.inl (by omega)))
  rw [le_div_iff₀ hpos_cb]
  have hsub : 2 ^ (n - 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hnat : 2 ^ (2 ^ (n - 2)) * circuitCodeBound n s ≤
      2 ^ (2 ^ n) * sliceMatchCount n s (sliceTable A n) := by
    calc 2 ^ (2 ^ (n - 2)) * circuitCodeBound n s
        ≤ 2 ^ (2 ^ (n - 2)) * 2 ^ (2 ^ n - 2 ^ (n - 2)) := Nat.mul_le_mul_left _ hcb
      _ = 2 ^ (2 ^ (n - 2) + (2 ^ n - 2 ^ (n - 2))) := (Nat.pow_add _ _ _).symm
      _ = 2 ^ (2 ^ n) := by rw [Nat.add_sub_of_le hsub]
      _ = 2 ^ (2 ^ n) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (2 ^ n) * sliceMatchCount n s (sliceTable A n) := Nat.mul_le_mul_left _ hcnt
  exact_mod_cast hnat

/-- Finite partial sum plus exact tail `2^{-(K+1)}` for the infinite Borel–Cantelli martingale. -/
def bcPartial (s : Nat → Nat) (K : Nat) (w : Prefix) : ℚ :=
  ((List.range (K + 1)).map fun k =>
    sliceMartingale k (s k) w / (2 ^ (k + 1) : ℚ)).sum +
  1 / (2 ^ (K + 1) : ℚ)

/-- Exact finite-closed-form infinite Borel–Cantelli martingale `∑_{k=0}^∞ 2^{-(k+1)} d_k(w)`. -/
def bcMartingale (s : Nat → Nat) (w : Prefix) : ℚ :=
  bcPartial s (sliceOf w.length) w

/-- One-step tail invariance: whenever `w.length ≤ sliceEnd K`, increasing the cutoff from `K` to
`K + 1` leaves `bcPartial` identically unchanged. -/
theorem bcPartial_succ_eq {s : Nat → Nat} {K : Nat} {w : Prefix} (hw : w.length ≤ sliceEnd K) :
    bcPartial s (K + 1) w = bcPartial s K w := by
  unfold bcPartial
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have h1 : sliceMartingale (K + 1) (s (K + 1)) w = 1 :=
    sliceMartingale_before_start (by simpa [sliceEnd_eq_sliceStart_succ] using hw)
  rw [h1]
  have hpow : (2 : ℚ) ^ (K + 1 + 1) = 2 * (2 : ℚ) ^ (K + 1) := by
    rw [pow_succ]; ring
  rw [hpow]
  have hhalf : (1 : ℚ) / (2 * (2 : ℚ) ^ (K + 1)) + 1 / (2 * (2 : ℚ) ^ (K + 1)) =
      1 / (2 : ℚ) ^ (K + 1) := by
    rw [← add_div, show (1 : ℚ) + 1 = 2 * 1 by norm_num,
      mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]
  linarith

/-- General cutoff invariance: for every `K ≥ sliceOf w.length`, `bcPartial s K w = bcMartingale s w`. -/
theorem bcPartial_eq_bcMartingale {s : Nat → Nat} {K : Nat} {w : Prefix}
    (hK : sliceOf w.length ≤ K) :
    bcPartial s K w = bcMartingale s w := by
  induction K with
  | zero =>
      have h0 : sliceOf w.length = 0 := by omega
      unfold bcMartingale; rw [h0]
  | succ K ih =>
      by_cases heq : sliceOf w.length = K + 1
      · unfold bcMartingale; rw [heq]
      · have hle : sliceOf w.length ≤ K := by omega
        have hw : w.length ≤ sliceEnd K :=
          le_trans (le_sliceEnd_sliceOf w.length)
            (by rw [sliceEnd_eq_sliceStart_succ, sliceEnd_eq_sliceStart_succ]
                exact sliceStart_mono (by omega))
        rw [bcPartial_succ_eq hw, ih hle]

/-- `bcMartingale s [] = 1`. -/
theorem bcMartingale_nil (s : Nat → Nat) : bcMartingale s [] = 1 := by
  have h0 : sliceOf ([] : Prefix).length = 0 := by decide
  unfold bcMartingale bcPartial
  rw [h0]
  simp [sliceMartingale]
  norm_num

/-- `bcMartingale s w` is nonnegative for every prefix `w`. -/
theorem bcMartingale_nonneg (s : Nat → Nat) (w : Prefix) : 0 ≤ bcMartingale s w := by
  unfold bcMartingale bcPartial
  apply add_nonneg
  · have hsum : ∀ xs : List ℚ, (∀ x ∈ xs, 0 ≤ x) → 0 ≤ xs.sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons a tl ih =>
          intro h
          simp only [List.sum_cons]
          exact add_nonneg (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem a hy))
    apply hsum
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    exact div_nonneg (sliceMartingale_nonneg k (s k) w) (by positivity)
  · positivity

private theorem list_sum_map_add {α : Type} (f g : α → ℚ) :
    ∀ xs : List α, (xs.map f).sum + (xs.map g).sum = (xs.map fun x => f x + g x).sum
  | [] => by simp
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons]
      have ih := list_sum_map_add f g xs
      linarith

private theorem list_sum_map_mul_left {α : Type} (c : ℚ) (f : α → ℚ) :
    ∀ xs : List α, (xs.map fun x => c * f x).sum = c * (xs.map f).sum
  | [] => by simp
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons]
      rw [list_sum_map_mul_left c f xs]
      ring

/-- `bcMartingale s` is an exact rational martingale for every size function `s : Nat → Nat`. -/
theorem bcMartingale_isMartingale (s : Nat → Nat) : IsMartingale (bcMartingale s) := by
  refine ⟨bcMartingale_nonneg s, fun w => ?_⟩
  let K : Nat := max (sliceOf w.length) (sliceOf (w.length + 1))
  have hK0 : sliceOf w.length ≤ K := le_max_left _ _
  have hK1 : sliceOf (w ++ [false]).length ≤ K := by
    rw [List.length_append, List.length_singleton]; exact le_max_right _ _
  have hK2 : sliceOf (w ++ [true]).length ≤ K := by
    rw [List.length_append, List.length_singleton]; exact le_max_right _ _
  rw [← bcPartial_eq_bcMartingale hK0, ← bcPartial_eq_bcMartingale hK1, ← bcPartial_eq_bcMartingale hK2]
  unfold bcPartial
  have hsum :
      ((List.range (K + 1)).map fun k => sliceMartingale k (s k) (w ++ [false]) / (2 ^ (k + 1) : ℚ)).sum +
      ((List.range (K + 1)).map fun k => sliceMartingale k (s k) (w ++ [true]) / (2 ^ (k + 1) : ℚ)).sum =
      2 * ((List.range (K + 1)).map fun k => sliceMartingale k (s k) w / (2 ^ (k + 1) : ℚ)).sum := by
    rw [list_sum_map_add, ← list_sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [← add_div, (sliceMartingale_isMartingale k (s k)).2 w, mul_div_assoc]
  linarith

private theorem mem_le_list_sum_of_nonneg {x : ℚ} :
    ∀ {xs : List ℚ}, (∀ y ∈ xs, 0 ≤ y) → x ∈ xs → x ≤ xs.sum
  | [], _, hx => by cases hx
  | a :: tl, hnn, hx => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have htl_nn : ∀ y ∈ tl, 0 ≤ y := fun y hy => hnn y (List.mem_cons_of_mem x hy)
        have htl : 0 ≤ tl.sum := by
          clear hx hnn
          induction tl with
          | nil => simp
          | cons b bs ih =>
              simp only [List.sum_cons]
              exact add_nonneg (htl_nn b List.mem_cons_self)
                (ih fun y hy => htl_nn y (List.mem_cons_of_mem b hy))
        linarith
      · have ha : 0 ≤ a := hnn a List.mem_cons_self
        have hle := mem_le_list_sum_of_nonneg (fun y hy => hnn y (List.mem_cons_of_mem a hy)) hmem
        linarith

/-- Any single slice term `k ≤ sliceOf w.length` lower-bounds `bcMartingale s w`. -/
theorem bcMartingale_ge_sliceTerm {s : Nat → Nat} {k : Nat} {w : Prefix}
    (hk : k ≤ sliceOf w.length) :
    sliceMartingale k (s k) w / (2 ^ (k + 1) : ℚ) ≤ bcMartingale s w := by
  unfold bcMartingale bcPartial
  have hmem : sliceMartingale k (s k) w / (2 ^ (k + 1) : ℚ) ∈
      (List.range (sliceOf w.length + 1)).map fun j =>
        sliceMartingale j (s j) w / (2 ^ (j + 1) : ℚ) :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
  have hle : sliceMartingale k (s k) w / (2 ^ (k + 1) : ℚ) ≤
      ((List.range (sliceOf w.length + 1)).map fun j =>
        sliceMartingale j (s j) w / (2 ^ (j + 1) : ℚ)).sum := by
    apply mem_le_list_sum_of_nonneg _ hmem
    intro y hy
    rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
    exact div_nonneg (sliceMartingale_nonneg j (s j) w) (by positivity)
  have htail : (0 : ℚ) ≤ 1 / (2 ^ (sliceOf w.length + 1) : ℚ) := by positivity
  linarith

/-- On slice `n`, `sliceOf (sliceEnd n) = n + 1`. -/
theorem sliceOf_sliceEnd (n : Nat) : sliceOf (sliceEnd n) = n + 1 := by
  unfold sliceOf sliceEnd
  have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  rw [Nat.sub_add_cancel hpos, Nat.log_pow (by omega : 1 < 2)]

/-- Super-exponential gain of `bcMartingale s` on any hitting slice `n ≥ 5` with `s n ≤ 2 ^ n / (4 * n)`. -/
theorem bcMartingale_hit_ge {s : Nat → Nat} {n : Nat} {A : Lang}
    (hn : 5 ≤ n) (hs : s n ≤ 2 ^ n / (4 * n))
    (hhit : IsCircuitSizeAtMost n (s n) (sliceTable A n)) :
    ((2 ^ (2 ^ (n - 2) - (n + 1)) : Nat) : ℚ) ≤ bcMartingale s (charPrefix A (sliceEnd n)) := by
  have hslice_le : n ≤ sliceOf (charPrefix A (sliceEnd n)).length := by
    rw [charPrefix_length, sliceOf_sliceEnd]; omega
  have hterm := bcMartingale_ge_sliceTerm (s := s) hslice_le
  have hhit_q := sliceMartingale_hit_ge hn hs hhit
  have hdiv : ((2 ^ (2 ^ (n - 2)) : Nat) : ℚ) / (2 ^ (n + 1) : ℚ) ≤
      sliceMartingale n (s n) (charPrefix A (sliceEnd n)) / (2 ^ (n + 1) : ℚ) :=
    div_le_div_of_nonneg_right hhit_q (by positivity)
  have hexp_le : n + 1 ≤ 2 ^ (n - 2) := by
    have h4 : ∀ m : Nat, 5 ≤ m → m + 1 ≤ 2 ^ (m - 2) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
          by_cases h5 : 5 ≤ m
          · have h1 := ih h5
            have heq : m + 1 - 2 = (m - 2) + 1 := by omega
            rw [heq, Nat.pow_succ, Nat.mul_two]; omega
          · have : m + 1 = 5 := by omega
            rw [this]; decide
    exact h4 n hn
  have hpow_eq : ((2 ^ (2 ^ (n - 2) - (n + 1)) : Nat) : ℚ) =
      ((2 ^ (2 ^ (n - 2)) : Nat) : ℚ) / (2 ^ (n + 1) : ℚ) := by
    have hpos : (2 ^ (n + 1) : ℚ) ≠ 0 := by positivity
    rw [eq_div_iff hpos]
    have hnat : 2 ^ (2 ^ (n - 2) - (n + 1)) * 2 ^ (n + 1) = 2 ^ (2 ^ (n - 2)) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hexp_le]
    exact_mod_cast hnat
  linarith

/-- Whenever `s n ≤ 2 ^ n / (4 * n)` eventually (`∀ n ≥ N₀`), `bcMartingale s` succeeds on EVERY
language `A ∈ IOSizeClass s`. -/
theorem bcMartingale_succeeds_on_ioSize {s : Nat → Nat}
    (hdom : ∃ N₀ : Nat, 5 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n → s n ≤ 2 ^ n / (4 * n)) :
    ∀ A ∈ IOSizeClass s, Succeeds (bcMartingale s) A := by
  rcases hdom with ⟨N₀, hN₀5, hN₀⟩
  intro A hA B
  obtain ⟨n, hn, hhit⟩ := hA (max N₀ (B + 6))
  have h5 : 5 ≤ n := by omega
  have hN₀n : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hBn : B + 6 ≤ n := le_trans (le_max_right _ _) hn
  have hgain := bcMartingale_hit_ge h5 (hN₀ n hN₀n) hhit
  have hgrow : ∀ m : Nat, 6 ≤ m → m ≤ 2 ^ (m - 2) - (m + 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
        by_cases h6 : 6 ≤ m
        · have h1 := ih h6
          have heq : m + 1 - 2 = (m - 2) + 1 := by omega
          rw [heq, Nat.pow_succ, Nat.mul_two]
          have hpos : m + 2 ≤ 2 ^ (m - 2) := by omega
          omega
        · have : m + 1 = 6 := by omega
          rw [this]; decide
  have hB_le_pow : B ≤ 2 ^ (2 ^ (n - 2) - (n + 1)) := by
    have h1 : B ≤ n := by omega
    have h2 : n ≤ 2 ^ (n - 2) - (n + 1) := hgrow n (by omega)
    exact le_trans (le_trans h1 h2) (Nat.le_of_lt Nat.lt_two_pow_self)
  refine ⟨sliceEnd n, ?_⟩
  have hBq : (B : ℚ) ≤ ((2 ^ (2 ^ (n - 2) - (n + 1)) : Nat) : ℚ) := by exact_mod_cast hB_le_pow
  linarith

/-! ## Section 2: Concrete `WordProg` Realization (`PSPACEMartingale` and `p2Martingale`) -/

private theorem nat_size_pow_le (base : Nat) :
    ∀ k : Nat, Nat.size (base ^ k) ≤ k * Nat.size base + 1
  | 0 => by simp
  | k + 1 => by
      rw [Nat.pow_succ]
      have hm := nat_size_mul_le (base ^ k) base
      have ih := nat_size_pow_le base k
      have h1 : (k + 1) * Nat.size base = k * Nat.size base + Nat.size base := by ring
      omega

private theorem nat_size_le_self (x : Nat) : Nat.size x ≤ x :=
  nat_size_le_of_lt_two_pow Nat.lt_two_pow_self

private theorem nat_size_pow2 (k : Nat) : Nat.size (2 ^ k) = k + 1 := by
  have h1 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
  have h2 : Nat.size (2 ^ k) ≤ k + 1 := nat_size_le_of_lt_two_pow h1
  have h3 : 2 ^ k < 2 ^ Nat.size (2 ^ k) := Nat.lt_size_self (2 ^ k)
  have h4 : k < Nat.size (2 ^ k) := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h3
  omega

private theorem ebVar (i : Nat) (env : List Val) (v : Val) (h : env.getD i (.nat 0) = v := by rfl) :
    EvalBound (.var i) env v (valSize v + 1) (envSize env + valSize v) := by
  rw [← h]; exact evalBound_var i env

private theorem ebFst {a : WordProg} {env : List Val} {v₁ v₂ : Val} {ta sa S : Nat}
    (ha : EvalBound a env (.pair v₁ v₂) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + valSize v₁ ≤ S) :
    EvalBound (.unOp .fstOp a) env v₁ (ta + valSize v₁ + 1) S :=
  evalBound_weaken (evalBound_unOp .fstOp ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebSnd {a : WordProg} {env : List Val} {v₁ v₂ : Val} {ta sa S : Nat}
    (ha : EvalBound a env (.pair v₁ v₂) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + valSize v₂ ≤ S) :
    EvalBound (.unOp .sndOp a) env v₂ (ta + valSize v₂ + 1) S :=
  evalBound_weaken (evalBound_unOp .sndOp ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebPow2 {a : WordProg} {env : List Val} {n ta sa S : Nat}
    (ha : EvalBound a env (.nat n) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + valSize (.nat (2 ^ n)) ≤ S) :
    EvalBound (.unOp .pow2Nat a) env (.nat (2 ^ n)) (ta + valSize (.nat (2 ^ n)) + 1) S :=
  evalBound_weaken (evalBound_unOp .pow2Nat ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebLog2 {a : WordProg} {env : List Val} {n ta sa S : Nat}
    (ha : EvalBound a env (.nat n) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + valSize (.nat (Nat.log 2 n)) ≤ S) :
    EvalBound (.unOp .log2Nat a) env (.nat (Nat.log 2 n))
      (ta + valSize (.nat (Nat.log 2 n)) + 1) S :=
  evalBound_weaken (evalBound_unOp .log2Nat ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebWordLen {a : WordProg} {env : List Val} {w : Word} {ta sa S : Nat}
    (ha : EvalBound a env (.word w) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + valSize (.nat w.length) ≤ S) :
    EvalBound (.unOp .wordLen a) env (.nat w.length) (ta + valSize (.nat w.length) + 1) S :=
  evalBound_weaken (evalBound_unOp .wordLen ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebNatToWord {a : WordProg} {env : List Val} {n ta sa S : Nat}
    (ha : EvalBound a env (.nat n) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + valSize (.word (natToWord n)) ≤ S) :
    EvalBound (.unOp .natToWordOp a) env (.word (natToWord n))
      (ta + valSize (.word (natToWord n)) + 1) S :=
  evalBound_weaken (evalBound_unOp .natToWordOp ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebWordToNat {a : WordProg} {env : List Val} {w : Word} {ta sa S : Nat}
    (ha : EvalBound a env (.word w) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + valSize (.nat (wordToNat w)) ≤ S) :
    EvalBound (.unOp .wordToNatOp a) env (.nat (wordToNat w))
      (ta + valSize (.nat (wordToNat w)) + 1) S :=
  evalBound_weaken (evalBound_unOp .wordToNatOp ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebLastBit {a : WordProg} {env : List Val} {w : Word} {ta sa S : Nat}
    (ha : EvalBound a env (.word w) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + 1 ≤ S) :
    EvalBound (.unOp .lastBit a) env (.bool (w.getLastD false)) (ta + 2) S :=
  evalBound_weaken (evalBound_unOp .lastBit ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebAdd {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.nat x) + sb ≤ S)
    (h3 : envSize env + valSize (.nat (x + y)) ≤ S) :
    EvalBound (.binOp .addN a b) env (.nat (x + y)) (ta + tb + valSize (.nat (x + y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .addN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebSub {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.nat x) + sb ≤ S)
    (h3 : envSize env + valSize (.nat (x - y)) ≤ S) :
    EvalBound (.binOp .subN a b) env (.nat (x - y)) (ta + tb + valSize (.nat (x - y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .subN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebMul {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.nat x) + sb ≤ S)
    (h3 : envSize env + valSize (.nat (x * y)) ≤ S) :
    EvalBound (.binOp .mulN a b) env (.nat (x * y)) (ta + tb + valSize (.nat (x * y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .mulN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebDiv {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.nat x) + sb ≤ S)
    (h3 : envSize env + valSize (.nat (x / y)) ≤ S) :
    EvalBound (.binOp .divN a b) env (.nat (x / y)) (ta + tb + valSize (.nat (x / y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .divN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebMod {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.nat x) + sb ≤ S)
    (h3 : envSize env + valSize (.nat (x % y)) ≤ S) :
    EvalBound (.binOp .modN a b) env (.nat (x % y)) (ta + tb + valSize (.nat (x % y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .modN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebLtN {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.nat x) + sb ≤ S) (h3 : envSize env + 1 ≤ S) :
    EvalBound (.binOp .ltN a b) env (.bool (decide (x < y))) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .ltN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebLeN {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.nat x) + sb ≤ S) (h3 : envSize env + 1 ≤ S) :
    EvalBound (.binOp .leN a b) env (.bool (decide (x ≤ y))) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .leN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebEqVal {a b : WordProg} {env : List Val} {va vb : Val} {ta sa tb sb S : Nat}
    (ha : EvalBound a env va ta sa) (hb : EvalBound b env vb tb sb)
    (h1 : sa ≤ S) (h2 : valSize va + sb ≤ S) (h3 : envSize env + 1 ≤ S) :
    EvalBound (.binOp .eqVal a b) env (.bool (decide (va = vb))) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .eqVal ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebAndB {a b : WordProg} {env : List Val} {x y : Bool} {ta sa tb sb S : Nat}
    (ha : EvalBound a env (.bool x) ta sa) (hb : EvalBound b env (.bool y) tb sb)
    (h1 : sa ≤ S) (h2 : 1 + sb ≤ S) (h3 : envSize env + 1 ≤ S) :
    EvalBound (.binOp .andB a b) env (.bool (x && y)) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .andB ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebXorB {a b : WordProg} {env : List Val} {x y : Bool} {ta sa tb sb S : Nat}
    (ha : EvalBound a env (.bool x) ta sa) (hb : EvalBound b env (.bool y) tb sb)
    (h1 : sa ≤ S) (h2 : 1 + sb ≤ S) (h3 : envSize env + 1 ≤ S) :
    EvalBound (.binOp .xorB a b) env (.bool (xor x y)) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .xorB ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebGetBit {a b : WordProg} {env : List Val} {w : Word} {i ta sa tb sb S : Nat}
    (ha : EvalBound a env (.word w) ta sa) (hb : EvalBound b env (.nat i) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.word w) + sb ≤ S) (h3 : envSize env + 1 ≤ S) :
    EvalBound (.binOp .getBit a b) env (.bool (w.getD i false)) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .getBit ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebSnocBit {a b : WordProg} {env : List Val} {w : Word} {x : Bool}
    {ta sa tb sb S : Nat}
    (ha : EvalBound a env (.word w) ta sa) (hb : EvalBound b env (.bool x) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.word w) + sb ≤ S)
    (h3 : envSize env + valSize (.word (w ++ [x])) ≤ S) :
    EvalBound (.binOp .snocBit a b) env (.word (w ++ [x]))
      (ta + tb + valSize (.word (w ++ [x])) + 1) S :=
  evalBound_weaken (evalBound_binOp .snocBit ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebTakeW {a b : WordProg} {env : List Val} {w : Word} {i ta sa tb sb S : Nat}
    (ha : EvalBound a env (.word w) ta sa) (hb : EvalBound b env (.nat i) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.word w) + sb ≤ S)
    (h3 : envSize env + valSize (.word (w.take i)) ≤ S) :
    EvalBound (.binOp .takeW a b) env (.word (w.take i))
      (ta + tb + valSize (.word (w.take i)) + 1) S :=
  evalBound_weaken (evalBound_binOp .takeW ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebDropW {a b : WordProg} {env : List Val} {w : Word} {i ta sa tb sb S : Nat}
    (ha : EvalBound a env (.word w) ta sa) (hb : EvalBound b env (.nat i) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.word w) + sb ≤ S)
    (h3 : envSize env + valSize (.word (w.drop i)) ≤ S) :
    EvalBound (.binOp .dropW a b) env (.word (w.drop i))
      (ta + tb + valSize (.word (w.drop i)) + 1) S :=
  evalBound_weaken (evalBound_binOp .dropW ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebTestBit {a b : WordProg} {env : List Val} {x i ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat i) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.nat x) + sb ≤ S) (h3 : envSize env + 1 ≤ S) :
    EvalBound (.binOp .testBitN a b) env (.bool (x.testBit i)) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .testBitN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebLetS {a b : WordProg} {env : List Val} {va vb : Val} {ta tb S : Nat}
    (ha : EvalBound a env va ta S) (hb : EvalBound b (va :: env) vb tb S) :
    EvalBound (.letIn a b) env vb (ta + tb + 1) S :=
  evalBound_weaken (evalBound_letIn ha hb) (Nat.le_refl _) (max_le (Nat.le_refl S) (Nat.le_refl S))

private theorem ebIfTrueS {c t e : WordProg} {env : List Val} {vc vt : Val} {tc tt S : Nat}
    (hc : EvalBound c env vc tc S) (hcond : vc.asBool = true) (ht : EvalBound t env vt tt S) :
    EvalBound (.ifThenElse c t e) env vt (tc + tt + 1) S :=
  evalBound_weaken (evalBound_if_true hc hcond ht) (Nat.le_refl _) (max_le (Nat.le_refl S) (Nat.le_refl S))

private theorem ebIfFalseS {c t e : WordProg} {env : List Val} {vc ve : Val} {tc te S : Nat}
    (hc : EvalBound c env vc tc S) (hcond : vc.asBool = false) (he : EvalBound e env ve te S) :
    EvalBound (.ifThenElse c t e) env ve (tc + te + 1) S :=
  evalBound_weaken (evalBound_if_false hc hcond he) (Nat.le_refl _) (max_le (Nat.le_refl S) (Nat.le_refl S))

private theorem ebPairS {a b : WordProg} {env : List Val} {va vb : Val} {ta sa tb sb S : Nat}
    (ha : EvalBound a env va ta sa) (hb : EvalBound b env vb tb sb)
    (h1 : sa ≤ S) (h2 : valSize va + sb ≤ S) (h3 : envSize env + (valSize va + valSize vb + 1) ≤ S) :
    EvalBound (.mkPair a b) env (.pair va vb) (ta + tb + (valSize va + valSize vb + 1) + 1) S :=
  evalBound_weaken (evalBound_mkPair ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebCallS {f a : WordProg} {env : List Val} {va vf : Val} {ta sa tf sf S : Nat}
    (ha : EvalBound a env va ta sa) (hf : EvalBound f [va] vf tf sf)
    (h1 : sa ≤ S) (h2 : envSize env + sf ≤ S) :
    EvalBound (.call1 f a) env vf (ta + tf + 1) S :=
  evalBound_weaken (evalBound_call1 ha hf) (Nat.le_refl _) (max_le h1 h2)

private theorem ebForLoopS {bound init body : WordProg} {env : List Val}
    {N : Nat} {v0 : Val} {tb sb ti si T_step S_step : Nat}
    (Inv : Nat → Val → Prop)
    (hbound : EvalBound bound env (.nat N) tb sb)
    (hinit : EvalBound init env v0 ti si)
    (hInv0 : Inv 0 v0)
    (h1 : sb ≤ S_step) (h2 : si ≤ S_step)
    (hstep : ∀ idx acc, idx < N → Inv idx acc →
      ∃ v' t', EvalBound body (acc :: .nat idx :: env) v' t' S_step ∧
        Inv (idx + 1) v' ∧ t' + valSize (.nat idx) + 1 ≤ T_step) :
    ∃ vf, Inv N vf ∧
      EvalBound (.forLoop bound init body) env vf (tb + ti + 1 + N * T_step) S_step :=
  evalBound_forLoop Inv hbound hinit hInv0 (max_le h1 h2) hstep

private theorem two_pow_size_sub_one_le {m : Nat} (hm : 1 ≤ m) :
    2 ^ (Nat.size m - 1) ≤ m := by
  by_contra hlt
  have hle : Nat.size m ≤ Nat.size m - 1 := nat_size_le_of_lt_two_pow (Nat.lt_of_not_ge hlt)
  have hpos : 0 < Nat.size m := Nat.size_pos.mpr hm
  omega

/-- Closed 1-arg `WordProg` on `.pair (.nat base) (.nat e)` computing `.nat (base ^ e)`. -/
def powNatProg : WordProg :=
  .forLoop (.unOp .sndOp (.var 0)) (.cNat 1)
    (.binOp .mulN (.var 0) (.unOp .fstOp (.var 2)))

/-- `EvalBound` specification of `powNatProg`. -/
theorem powNatProg_evalBound (base e : Nat) :
    let S := 8 * (e * Nat.size base + Nat.size base + Nat.size e + 10)
    EvalBound powNatProg [.pair (.nat base) (.nat e)] (.nat (base ^ e)) ((e + 1) * S) S := by
  intro S
  have hSdef : S = 8 * (e * Nat.size base + Nat.size base + Nat.size e + 10) := rfl
  let env : List Val := [.pair (.nat base) (.nat e)]
  have henv : envSize env = Nat.size base + Nat.size e + 3 := by
    simp [env, envSize, valSize]; omega
  have hb := ebSnd (ebVar 0 env (.pair (.nat base) (.nat e))) (S := S)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hi := evalBound_cNat 1 env
  have h1 : Nat.size 1 = 1 := by decide
  let Inv : Nat → Val → Prop := fun idx acc => acc = .nat (base ^ idx)
  have hloop := ebForLoopS (T_step := S) (S_step := S) Inv hb hi rfl
    (Nat.le_refl S) (by omega)
    (fun idx acc hlt hacc => by
      subst hacc
      have hidx_le : Nat.size idx ≤ Nat.size e := Nat.size_le_size (Nat.le_of_lt hlt)
      have hs1 : Nat.size (base ^ idx) ≤ e * Nat.size base + 1 := by
        have := nat_size_pow_le base idx
        have := Nat.mul_le_mul_right (Nat.size base) (Nat.le_of_lt hlt)
        omega
      have hs2 : Nat.size (base ^ idx * base) ≤ e * Nat.size base + Nat.size base + 1 := by
        have := nat_size_mul_le (base ^ idx) base; omega
      let env' : List Val := .nat (base ^ idx) :: .nat idx :: env
      have henv' : envSize env' ≤ Nat.size (base ^ idx) + Nat.size idx + envSize env + 2 := by
        simp [env', envSize, valSize]; omega
      have hbase := ebFst (ebVar 2 env' (.pair (.nat base) (.nat e)))
        (S := envSize env' + Nat.size base + Nat.size e + 3)
        (by dsimp only [valSize]; omega)
        (by dsimp only [valSize]; omega)
      have hbody := ebMul (ebVar 0 env' (.nat (base ^ idx))) hbase (S := S)
        (by dsimp only [valSize]; omega)
        (by dsimp only [valSize]; omega)
        (by dsimp only [valSize]; omega)
      refine ⟨_, _, hbody, by simp [Inv, Nat.pow_succ], ?_⟩
      dsimp only [valSize]
      omega)
  obtain ⟨vf, hvf, hev⟩ := hloop
  dsimp only [Inv] at hvf
  subst hvf
  refine evalBound_weaken hev ?_ (Nat.le_refl _)
  have hmul : (e + 1) * S = S + e * S := by ring
  dsimp only [valSize]
  omega

/-- Closed 1-arg `WordProg` on `.pair (.nat n) (.nat s)` computing `.nat (circuitCodeBound n s)`. -/
def circuitCodeBoundProg : WordProg :=
  .letIn (.binOp .addN (.unOp .fstOp (.var 0)) (.unOp .sndOp (.var 0)))
    (.letIn (.binOp .mulN (.binOp .mulN (.cNat 16) (.var 0)) (.var 0))
      (.binOp .mulN
        (.binOp .addN (.cNat 2) (.binOp .mulN (.cNat 2) (.var 1)))
        (.call1 powNatProg (.mkPair (.var 0) (.unOp .sndOp (.var 2))))))

/-- `EvalBound` specification of `circuitCodeBoundProg`. -/
theorem circuitCodeBoundProg_evalBound (n s : Nat) :
    EvalBound circuitCodeBoundProg [.pair (.nat n) (.nat s)]
      (.nat (circuitCodeBound n s))
      ((s + 2) * (32 * (s * (2 * Nat.size (n + s) + 6) + Nat.size n + Nat.size s + 20)))
      (32 * (s * (2 * Nat.size (n + s) + 6) + Nat.size n + Nat.size s + 20)) := by
  set B := s * (2 * Nat.size (n + s) + 6) + Nat.size n + Nat.size s + 20 with hB_eq
  set W := n + s with hWdef
  set R := 16 * W * W with hRdef
  have h16 : Nat.size 16 = 5 := by decide
  have h2 : Nat.size 2 = 2 := by decide
  have hW_sz : Nat.size W ≤ max (Nat.size n) (Nat.size s) + 1 := nat_size_add_le n s
  have h16W_sz : Nat.size (16 * W) ≤ Nat.size W + 5 := by
    have := nat_size_mul_le 16 W; omega
  have hR_sz : Nat.size R ≤ 2 * Nat.size W + 5 := by
    rw [hRdef]; have := nat_size_mul_le (16 * W) W; omega
  have h2W_sz : Nat.size (2 * W) ≤ Nat.size W + 2 := by
    have := nat_size_mul_le 2 W; omega
  have hhead_sz : Nat.size (2 + 2 * W) ≤ Nat.size W + 4 := by
    have := nat_size_add_le 2 (2 * W); omega
  have hpow_sz : Nat.size (R ^ s) ≤ s * (2 * Nat.size W + 5) + 1 := by
    have := nat_size_pow_le R s
    have := Nat.mul_le_mul_left s hR_sz
    omega
  have hcb_sz : Nat.size ((2 + 2 * W) * R ^ s) ≤
      Nat.size W + 4 + s * (2 * Nat.size W + 5) + 1 := by
    have := nat_size_mul_le (2 + 2 * W) (R ^ s); omega
  have hsR : s * Nat.size R ≤ s * (2 * Nat.size W + 5) := Nat.mul_le_mul_left s hR_sz
  have hBsplit : s * (2 * Nat.size W + 6) = s * (2 * Nat.size W + 5) + s := by ring
  have hB_ge : s * (2 * Nat.size W + 5) + s + Nat.size n + Nat.size s + 20 ≤ B := by
    rw [hB_eq, hBsplit]
  have hWn_s : Nat.size W ≤ Nat.size n + Nat.size s + 1 := by omega
  let env0 : List Val := [.pair (.nat n) (.nat s)]
  have henv0 : envSize env0 ≤ 2 * B := by
    have : envSize env0 = Nat.size n + Nat.size s + 3 := by simp [env0, envSize, valSize]; omega
    linarith
  have hf0 := ebFst (ebVar 0 env0 (.pair (.nat n) (.nat s))) (S := 4 * B)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hs0 := ebSnd (ebVar 0 env0 (.pair (.nat n) (.nat s))) (S := 4 * B)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have h1 := evalBound_weaken
    (ebAdd hf0 hs0 (S := 32 * B) (by linarith) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith))
    (T' := 6 * B) (S' := 32 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let env1 : List Val := .nat W :: env0
  have henv1 : envSize env1 ≤ 4 * B := by
    have : envSize env1 = Nat.size W + 1 + envSize env0 := by simp [env1, envSize, valSize]
    linarith
  have h16w := ebMul (evalBound_cNat 16 env1) (ebVar 0 env1 (.nat W)) (S := 8 * B)
    (by linarith) (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have h2e := evalBound_weaken
    (ebMul h16w (ebVar 0 env1 (.nat W)) (S := 32 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 8 * B) (S' := 32 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let env2 : List Val := .nat R :: env1
  have henv2 : envSize env2 ≤ 6 * B := by
    have : envSize env2 = Nat.size R + 1 + envSize env1 := by simp [env2, envSize, valSize]
    linarith
  have h2w := ebMul (evalBound_cNat 2 env2) (ebVar 1 env2 (.nat W)) (S := 8 * B)
    (by linarith) (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have h3a := evalBound_weaken
    (ebAdd (evalBound_cNat 2 env2) h2w (S := 10 * B)
      (by linarith) (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 6 * B) (S' := 10 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hsnd2 := ebSnd (ebVar 2 env2 (.pair (.nat n) (.nat s))) (S := 8 * B)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have h3arg := evalBound_weaken
    (ebPairS (ebVar 0 env2 (.nat R)) hsnd2 (S := 12 * B)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith))
    (T' := 8 * B) (S' := 12 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hS_pow : 8 * (s * Nat.size R + Nat.size R + Nat.size s + 10) ≤ 24 * B := by linarith
  have h3b := evalBound_weaken
    (ebCallS h3arg (powNatProg_evalBound R s) (S := 30 * B) (by linarith) (by linarith))
    (T' := 8 * B + (s + 1) * (24 * B) + 1) (S' := 30 * B)
    (by have := Nat.mul_le_mul_left (s + 1) hS_pow; linarith)
    (Nat.le_refl _)
  have h3 := ebMul h3a h3b (S := 32 * B)
    (by linarith) (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hfull := ebLetS h1 (ebLetS h2e h3)
  refine evalBound_weaken hfull ?_ (Nat.le_refl _)
  have hm1 : (s + 1) * (24 * B) ≤ (s + 1) * (32 * B) := Nat.mul_le_mul_left _ (by linarith)
  have hm2 : (s + 2) * (32 * B) = (s + 1) * (32 * B) + 32 * B := by ring
  dsimp only [valSize]
  linarith

/-- Single gate-decoding step of `evalCircuitCodeLoop`. -/
def evalCircuitCodeStep (W : Nat) (st : Nat × Word) : Nat × Word :=
  let R := 16 * W * W
  let gc := st.1 % R
  let op := gc % 16
  let q := gc / 16
  let lhs := q % W
  let rhs := q / W
  let a := st.2.getD lhs false
  let b := st.2.getD rhs false
  (st.1 / R, st.2 ++ [evalPureOp op a b])

/-- `evalCircuitCodeLoop W (j + 1) rem vals` equals applying `evalCircuitCodeStep W` to
`evalCircuitCodeLoop W j rem vals`. -/
theorem evalCircuitCodeLoop_succ_right (W : Nat) :
    ∀ (j rem : Nat) (vals : Word),
      evalCircuitCodeLoop W (j + 1) rem vals =
        evalCircuitCodeStep W (evalCircuitCodeLoop W j rem vals)
  | 0, _, _ => rfl
  | j + 1, _, _ => evalCircuitCodeLoop_succ_right W j _ _

private theorem evalCircuitCodeLoop_bounds (W : Nat) :
    ∀ (j rem : Nat) (vals : Word),
      (evalCircuitCodeLoop W j rem vals).1 ≤ rem ∧
      (evalCircuitCodeLoop W j rem vals).2.length = vals.length + j
  | 0, rem, vals => ⟨Nat.le_refl _, by simp [evalCircuitCodeLoop]⟩
  | j + 1, rem, vals => by
      rw [evalCircuitCodeLoop_succ_right]
      obtain ⟨h1, h2⟩ := evalCircuitCodeLoop_bounds W j rem vals
      dsimp only [evalCircuitCodeStep]
      exact ⟨le_trans (Nat.div_le_self _ _) h1, by simp [h2]; omega⟩

private def evalCircuitCodePairProg : WordProg :=
  .mkPair
    (.binOp .divN (.unOp .fstOp (.var 4)) (.var 6))
    (.binOp .snocBit (.unOp .sndOp (.var 4))
      (.binOp .testBitN
        (.binOp .modN (.var 3) (.cNat 16))
        (.binOp .addN
          (.ifThenElse (.var 1) (.cNat 2) (.cNat 0))
          (.ifThenElse (.var 0) (.cNat 1) (.cNat 0)))))

private def evalCircuitCodeBodyProg : WordProg :=
  .letIn (.binOp .modN (.unOp .fstOp (.var 0)) (.var 2))
    (.letIn (.binOp .divN (.var 0) (.cNat 16))
      (.letIn (.binOp .getBit (.unOp .sndOp (.var 2)) (.binOp .modN (.var 0) (.var 5)))
        (.letIn (.binOp .getBit (.unOp .sndOp (.var 3)) (.binOp .divN (.var 1) (.var 6)))
          evalCircuitCodePairProg)))

private def evalCircuitCodeTailProg : WordProg :=
  .letIn (.unOp .fstOp (.var 0))
    (.ifThenElse (.binOp .eqVal (.var 0) (.cNat 0))
      (.cBool false)
      (.ifThenElse (.binOp .eqVal (.var 0) (.cNat 1))
        (.cBool true)
        (.binOp .xorB
          (.binOp .getBit (.unOp .sndOp (.var 1))
            (.binOp .divN (.binOp .subN (.var 0) (.cNat 2)) (.cNat 2)))
          (.binOp .eqVal
            (.binOp .modN (.binOp .subN (.var 0) (.cNat 2)) (.cNat 2))
            (.cNat 1)))))

/-- Closed 1-arg `WordProg` on `.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))`
evaluating `evalCircuitCode n s code z`. -/
def evalCircuitCodeProg : WordProg :=
  .letIn (.binOp .addN (.unOp .fstOp (.unOp .fstOp (.var 0)))
      (.unOp .sndOp (.unOp .fstOp (.var 0))))
    (.letIn (.binOp .mulN (.binOp .mulN (.cNat 16) (.var 0)) (.var 0))
      (.letIn
        (.forLoop (.unOp .sndOp (.unOp .fstOp (.var 2)))
          (.unOp .sndOp (.var 2))
          evalCircuitCodeBodyProg)
        evalCircuitCodeTailProg))

private theorem evalCircuitCodePairProg_evalBound (B R gc q rem : Nat) (vals : Word) (a b : Bool)
    (rest : List Val)
    (hrem_sz : Nat.size rem ≤ B) (hR_sz : Nat.size R ≤ 3 * B) (hgc_sz : Nat.size gc ≤ B)
    (hdiv_sz : Nat.size (rem / R) ≤ B) (hvals_len : vals.length ≤ B)
    (hf4_sz : envSize (.bool b :: .bool a :: .nat q :: .nat gc :: .pair (.nat rem) (.word vals) :: rest) ≤ 15 * B)
    (h6 : rest.getD 1 (.nat 0) = .nat R) (hB : 20 ≤ B) :
    EvalBound evalCircuitCodePairProg
      (.bool b :: .bool a :: .nat q :: .nat gc :: .pair (.nat rem) (.word vals) :: rest)
      (.pair (.nat (rem / R)) (.word (vals ++ [evalPureOp (gc % 16) a b])))
      (24 * B) (60 * B) := by
  let f4 : List Val := .bool b :: .bool a :: .nat q :: .nat gc :: .pair (.nat rem) (.word vals) :: rest
  have h16 : Nat.size 16 = 5 := by decide
  have h2 : Nat.size 2 = 2 := by decide
  have h1 : Nat.size 1 = 1 := by decide
  have h0 : Nat.size 0 = 0 := by decide
  have hop_sz : Nat.size (gc % 16) ≤ 5 := by
    have : gc % 16 < 16 := Nat.mod_lt _ (by decide)
    exact le_trans (Nat.size_le_size (Nat.le_of_lt this)) (by decide)
  have hst_sz : valSize (.pair (.nat rem) (.word vals)) ≤ 3 * B := by
    have : valSize (.pair (.nat rem) (.word vals)) = Nat.size rem + 1 + (vals.length + 1) + 1 := rfl
    linarith
  have hif1 : EvalBound (.ifThenElse (.var 1) (.cNat 2) (.cNat 0)) f4
      (.nat (if a then 2 else 0)) 10 (18 * B) := by
    cases a with
    | true =>
        exact evalBound_weaken
          (ebIfTrueS (e := .cNat 0) (S := 18 * B)
            (evalBound_weaken (ebVar 1 f4 (.bool true)) (Nat.le_refl _) (S' := 18 * B)
              (by dsimp only [valSize]; linarith))
            rfl
            (evalBound_weaken (evalBound_cNat 2 f4) (Nat.le_refl _) (S' := 18 * B) (by linarith)))
          (by dsimp only [valSize]; linarith) (Nat.le_refl _)
    | false =>
        exact evalBound_weaken
          (ebIfFalseS (t := .cNat 2) (S := 18 * B)
            (evalBound_weaken (ebVar 1 f4 (.bool false)) (Nat.le_refl _) (S' := 18 * B)
              (by dsimp only [valSize]; linarith))
            rfl
            (evalBound_weaken (evalBound_cNat 0 f4) (Nat.le_refl _) (S' := 18 * B) (by linarith)))
          (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hif2 : EvalBound (.ifThenElse (.var 0) (.cNat 1) (.cNat 0)) f4
      (.nat (if b then 1 else 0)) 10 (18 * B) := by
    cases b with
    | true =>
        exact evalBound_weaken
          (ebIfTrueS (e := .cNat 0) (S := 18 * B)
            (evalBound_weaken (ebVar 0 f4 (.bool true)) (Nat.le_refl _) (S' := 18 * B)
              (by dsimp only [valSize]; linarith))
            rfl
            (evalBound_weaken (evalBound_cNat 1 f4) (Nat.le_refl _) (S' := 18 * B) (by linarith)))
          (by dsimp only [valSize]; linarith) (Nat.le_refl _)
    | false =>
        exact evalBound_weaken
          (ebIfFalseS (t := .cNat 1) (S := 18 * B)
            (evalBound_weaken (ebVar 0 f4 (.bool false)) (Nat.le_refl _) (S' := 18 * B)
              (by dsimp only [valSize]; linarith))
            rfl
            (evalBound_weaken (evalBound_cNat 0 f4) (Nat.le_refl _) (S' := 18 * B) (by linarith)))
          (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hbitIdx_sz : Nat.size ((if a then 2 else 0) + (if b then 1 else 0)) ≤ 3 := by
    cases a <;> cases b <;> decide
  have hif1_sz : Nat.size (if a then 2 else 0) ≤ 2 := by cases a <;> decide
  have hbit_op := evalBound_weaken
    (ebMod (ebVar 3 f4 (.nat gc)) (evalBound_cNat 16 f4) (S := 24 * B)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith))
    (T' := 4 * B) (S' := 24 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hbit_idx := evalBound_weaken
    (ebAdd hif1 hif2 (S := 24 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 30) (S' := 24 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hbit := evalBound_weaken
    (ebTestBit hbit_op hbit_idx (S := 30 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by linarith))
    (T' := 6 * B) (S' := 30 * B) (by linarith) (Nat.le_refl _)
  have hev_op : (gc % 16).testBit ((if a then 2 else 0) + (if b then 1 else 0)) =
      evalPureOp (gc % 16) a b := by
    cases a <;> cases b <;> simp [evalPureOp]
  rw [hev_op] at hbit
  have hp1_f := ebFst (ebVar 4 f4 (.pair (.nat rem) (.word vals))) (S := 24 * B)
    (by linarith) (by dsimp only [valSize]; linarith)
  have hvar6 : f4.getD 6 (.nat 0) = .nat R := by simpa [f4, List.getD] using h6
  have hp1 := evalBound_weaken
    (ebDiv hp1_f (ebVar 6 f4 (.nat R) hvar6) (S := 30 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 8 * B) (S' := 30 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hp2_w := ebSnd (ebVar 4 f4 (.pair (.nat rem) (.word vals))) (S := 24 * B)
    (by linarith) (by dsimp only [valSize]; linarith)
  have hp2 := evalBound_weaken
    (ebSnocBit hp2_w hbit (S := 38 * B) (by linarith)
      (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; simp only [List.length_append, List.length_singleton]; linarith))
    (T' := 12 * B) (S' := 38 * B)
    (by dsimp only [valSize]; simp only [List.length_append, List.length_singleton]; linarith)
    (Nat.le_refl _)
  exact evalBound_weaken
    (ebPairS hp1 hp2 (S := 60 * B) (by linarith)
      (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; simp only [List.length_append, List.length_singleton]; linarith))
    (by dsimp only [valSize]; simp only [List.length_append, List.length_singleton]; linarith)
    (Nat.le_refl _)

private theorem evalCircuitCodeBodyProg_evalBound (n s code idx : Nat) (z : Word)
    (st : Nat × Word) (hlt : idx < s) (hst1 : st.1 ≤ code) (hst2 : st.2.length = z.length + idx) :
    let W := n + s
    let R := 16 * W * W
    let B := Nat.size code + n + s + z.length + 20
    let e2 : List Val := [.nat R, .nat W, .pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))]
    EvalBound evalCircuitCodeBodyProg (.pair (.nat st.1) (.word st.2) :: .nat idx :: e2)
      (.pair (.nat (evalCircuitCodeStep W st).1) (.word (evalCircuitCodeStep W st).2))
      (55 * B) (60 * B) := by
  intro W R B e2
  have h16 : Nat.size 16 = 5 := by decide
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hs_sz : Nat.size s ≤ s := nat_size_le_self s
  have hW_sz : Nat.size W ≤ W := nat_size_le_self W
  have h16W_sz : Nat.size (16 * W) ≤ W + 5 := by have := nat_size_mul_le 16 W; omega
  have hR_sz : Nat.size R ≤ 2 * W + 5 := by dsimp only [R]; have := nat_size_mul_le (16 * W) W; omega
  have hrem_sz : Nat.size st.1 ≤ Nat.size code := Nat.size_le_size hst1
  have hgc_sz : Nat.size (st.1 % R) ≤ Nat.size code :=
    le_trans (Nat.size_le_size (Nat.mod_le _ _)) hrem_sz
  have hq_sz : Nat.size (st.1 % R / 16) ≤ Nat.size code :=
    le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hgc_sz
  have hlhs_sz : Nat.size (st.1 % R / 16 % W) ≤ Nat.size code :=
    le_trans (Nat.size_le_size (Nat.mod_le _ _)) hq_sz
  have hrhs_sz : Nat.size (st.1 % R / 16 / W) ≤ Nat.size code :=
    le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hq_sz
  have hdiv_sz : Nat.size (st.1 / R) ≤ Nat.size code :=
    le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hrem_sz
  have hidx_sz : Nat.size idx ≤ s := le_trans (nat_size_le_self idx) (Nat.le_of_lt hlt)
  have hBdef : B = Nat.size code + n + s + z.length + 20 := rfl
  have hWdef : W = n + s := rfl
  have hst_sz : valSize (.pair (.nat st.1) (.word st.2)) ≤ 2 * B := by
    have : valSize (.pair (.nat st.1) (.word st.2)) = Nat.size st.1 + 1 + (st.2.length + 1) + 1 := rfl
    linarith
  have he2_sz : envSize e2 ≤ 6 * B := by
    have : envSize e2 = Nat.size R + 1 + (Nat.size W + 1 +
        (Nat.size n + 1 + (Nat.size s + 1) + 1 + (Nat.size code + 1 + (z.length + 1) + 1) + 1 + 0)) := rfl
    linarith
  let f0 : List Val := .pair (.nat st.1) (.word st.2) :: .nat idx :: e2
  have hf0_sz : envSize f0 ≤ 9 * B := by
    have : envSize f0 = valSize (.pair (.nat st.1) (.word st.2)) + (Nat.size idx + 1 + envSize e2) := by
      simp [f0, envSize, valSize]
    linarith
  have hgc_fst := ebFst (ebVar 0 f0 (.pair (.nat st.1) (.word st.2))) (S := 14 * B)
    (by linarith) (by dsimp only [valSize]; linarith)
  have hgc := evalBound_weaken
    (ebMod hgc_fst (ebVar 2 f0 (.nat R)) (S := 60 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 6 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let f1 : List Val := .nat (st.1 % R) :: f0
  have hf1_sz : envSize f1 ≤ 11 * B := by
    have : envSize f1 = Nat.size (st.1 % R) + 1 + envSize f0 := by simp [f1, envSize, valSize]
    linarith
  have hq := evalBound_weaken
    (ebDiv (ebVar 0 f1 (.nat (st.1 % R))) (evalBound_cNat 16 f1) (S := 60 * B)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith))
    (T' := 4 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let f2 : List Val := .nat (st.1 % R / 16) :: f1
  have hf2_sz : envSize f2 ≤ 13 * B := by
    have : envSize f2 = Nat.size (st.1 % R / 16) + 1 + envSize f1 := by simp [f2, envSize, valSize]
    linarith
  have ha_idx := evalBound_weaken
    (ebMod (ebVar 0 f2 (.nat (st.1 % R / 16))) (ebVar 5 f2 (.nat W)) (S := 20 * B)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith))
    (T' := 4 * B) (S' := 20 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have ha_w := ebSnd (ebVar 2 f2 (.pair (.nat st.1) (.word st.2))) (S := 20 * B)
    (by linarith) (by dsimp only [valSize]; linarith)
  have ha := evalBound_weaken
    (ebGetBit ha_w ha_idx (S := 60 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by linarith))
    (T' := 8 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let f3 : List Val := .bool (st.2.getD (st.1 % R / 16 % W) false) :: f2
  have hf3_sz : envSize f3 ≤ 14 * B := by
    have : envSize f3 = 1 + envSize f2 := by simp [f3, envSize, valSize]
    linarith
  have hb_idx := evalBound_weaken
    (ebDiv (ebVar 1 f3 (.nat (st.1 % R / 16))) (ebVar 6 f3 (.nat W)) (S := 22 * B)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith))
    (T' := 4 * B) (S' := 22 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hb_w := ebSnd (ebVar 3 f3 (.pair (.nat st.1) (.word st.2))) (S := 22 * B)
    (by linarith) (by dsimp only [valSize]; linarith)
  have hb := evalBound_weaken
    (ebGetBit hb_w hb_idx (S := 60 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by linarith))
    (T' := 8 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hf4_sz : envSize (.bool (st.2.getD (st.1 % R / 16 / W) false) :: f3) ≤ 15 * B := by
    have : envSize (.bool (st.2.getD (st.1 % R / 16 / W) false) :: f3) = 1 + envSize f3 := by
      simp [envSize, valSize]
    linarith
  have hpair := evalCircuitCodePairProg_evalBound B R (st.1 % R) (st.1 % R / 16) st.1 st.2
    (st.2.getD (st.1 % R / 16 % W) false) (st.2.getD (st.1 % R / 16 / W) false)
    (.nat idx :: e2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    hf4_sz rfl (by linarith)
  exact evalBound_weaken (ebLetS hgc (ebLetS hq (ebLetS ha (ebLetS hb hpair))))
    (by linarith) (Nat.le_refl _)

private theorem evalCircuitCodeTailProg_evalBound (n s code outCode : Nat) (z vals : Word)
    (hfin1 : outCode ≤ code) (hfin2 : vals.length = z.length + s) :
    let W := n + s
    let R := 16 * W * W
    let B := Nat.size code + n + s + z.length + 20
    let e2 : List Val := [.nat R, .nat W, .pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))]
    EvalBound evalCircuitCodeTailProg (.pair (.nat outCode) (.word vals) :: e2)
      (.bool ((decodePureOut outCode).eval vals)) (36 * B) (60 * B) := by
  intro W R B e2
  have h16 : Nat.size 16 = 5 := by decide
  have h2 : Nat.size 2 = 2 := by decide
  have h1 : Nat.size 1 = 1 := by decide
  have h0 : Nat.size 0 = 0 := by decide
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hs_sz : Nat.size s ≤ s := nat_size_le_self s
  have hW_sz : Nat.size W ≤ W := nat_size_le_self W
  have h16W_sz : Nat.size (16 * W) ≤ W + 5 := by have := nat_size_mul_le 16 W; omega
  have hR_sz : Nat.size R ≤ 2 * W + 5 := by dsimp only [R]; have := nat_size_mul_le (16 * W) W; omega
  have hout_sz : Nat.size outCode ≤ Nat.size code := Nat.size_le_size hfin1
  have hsub_sz : Nat.size (outCode - 2) ≤ Nat.size code :=
    le_trans (Nat.size_le_size (Nat.sub_le _ _)) hout_sz
  have hdiv2_sz : Nat.size ((outCode - 2) / 2) ≤ Nat.size code :=
    le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hsub_sz
  have hmod2_sz : Nat.size ((outCode - 2) % 2) ≤ 2 := by
    have : (outCode - 2) % 2 < 2 := Nat.mod_lt _ (by decide)
    exact le_trans (Nat.size_le_size (Nat.le_of_lt this)) (by decide)
  have hBdef : B = Nat.size code + n + s + z.length + 20 := rfl
  have hWdef : W = n + s := rfl
  have hfin_sz : valSize (.pair (.nat outCode) (.word vals)) ≤ 2 * B := by
    have : valSize (.pair (.nat outCode) (.word vals)) = Nat.size outCode + 1 + (vals.length + 1) + 1 := rfl
    linarith
  have he2_sz : envSize e2 ≤ 6 * B := by
    have : envSize e2 = Nat.size R + 1 + (Nat.size W + 1 +
        (Nat.size n + 1 + (Nat.size s + 1) + 1 + (Nat.size code + 1 + (z.length + 1) + 1) + 1 + 0)) := rfl
    linarith
  let e3 : List Val := .pair (.nat outCode) (.word vals) :: e2
  have he3_sz : envSize e3 ≤ 8 * B := by
    have : envSize e3 = valSize (.pair (.nat outCode) (.word vals)) + envSize e2 := by simp [e3, envSize]
    linarith
  have hout_var := evalBound_weaken
    (ebFst (ebVar 0 e3 (.pair (.nat outCode) (.word vals))) (S := 60 * B)
      (by linarith) (by dsimp only [valSize]; linarith))
    (T' := 4 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let e4 : List Val := .nat outCode :: e3
  have he4_sz : envSize e4 ≤ 10 * B := by
    have : envSize e4 = Nat.size outCode + 1 + envSize e3 := by simp [e4, envSize, valSize]
    linarith
  let tailElse := WordProg.ifThenElse (.binOp .eqVal (.var 0) (.cNat 1)) (.cBool true)
    (.binOp .xorB
      (.binOp .getBit (.unOp .sndOp (.var 1))
        (.binOp .divN (.binOp .subN (.var 0) (.cNat 2)) (.cNat 2)))
      (.binOp .eqVal
        (.binOp .modN (.binOp .subN (.var 0) (.cNat 2)) (.cNat 2))
        (.cNat 1)))
  have htail : EvalBound
      (.ifThenElse (.binOp .eqVal (.var 0) (.cNat 0)) (.cBool false) tailElse)
      e4 (.bool ((decodePureOut outCode).eval vals)) (30 * B) (60 * B) := by
    have hc0 := evalBound_weaken
      (ebEqVal (ebVar 0 e4 (.nat outCode)) (evalBound_cNat 0 e4) (S := 60 * B)
        (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith) (by linarith))
      (T' := 3 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
    by_cases h0c : outCode = 0
    · have ht := ebIfTrueS (e := tailElse) (S := 60 * B) hc0 (by simp [h0c, Val.asBool])
        (evalBound_weaken (evalBound_cBool false e4) (Nat.le_refl _) (S' := 60 * B) (by linarith))
      have hev : (decodePureOut outCode).eval vals = false := by simp [decodePureOut, h0c, PureOut.eval]
      rw [hev]
      exact evalBound_weaken ht (by linarith) (Nat.le_refl _)
    · have hc1 := evalBound_weaken
        (ebEqVal (ebVar 0 e4 (.nat outCode)) (evalBound_cNat 1 e4) (S := 60 * B)
          (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith) (by linarith))
        (T' := 3 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
      by_cases h1c : outCode = 1
      · have hinner := ebIfTrueS (e := .binOp .xorB
            (.binOp .getBit (.unOp .sndOp (.var 1))
              (.binOp .divN (.binOp .subN (.var 0) (.cNat 2)) (.cNat 2)))
            (.binOp .eqVal
              (.binOp .modN (.binOp .subN (.var 0) (.cNat 2)) (.cNat 2))
              (.cNat 1))) (S := 60 * B) hc1 (by simp [h1c, Val.asBool])
          (evalBound_weaken (evalBound_cBool true e4) (Nat.le_refl _) (S' := 60 * B) (by linarith))
        have ht := ebIfFalseS (t := .cBool false) (S := 60 * B) hc0 (by simp [h0c, Val.asBool]) hinner
        have hev : (decodePureOut outCode).eval vals = true := by simp [decodePureOut, h1c, PureOut.eval]
        rw [hev]
        exact evalBound_weaken ht (by linarith) (Nat.le_refl _)
      · have hsub := evalBound_weaken
          (ebSub (ebVar 0 e4 (.nat outCode)) (evalBound_cNat 2 e4) (S := 16 * B)
            (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
            (by dsimp only [valSize]; linarith))
          (T' := 3 * B) (S' := 16 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
        have hdiv := evalBound_weaken
          (ebDiv hsub (evalBound_cNat 2 e4) (S := 20 * B) (by linarith)
            (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
          (T' := 5 * B) (S' := 20 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
        have hwire_w := ebSnd (ebVar 1 e4 (.pair (.nat outCode) (.word vals))) (S := 20 * B)
          (by linarith) (by dsimp only [valSize]; linarith)
        have hwire := evalBound_weaken
          (ebGetBit hwire_w hdiv (S := 30 * B) (by linarith)
            (by dsimp only [valSize]; linarith) (by linarith))
          (T' := 10 * B) (S' := 30 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
        have hmod := evalBound_weaken
          (ebMod hsub (evalBound_cNat 2 e4) (S := 20 * B) (by linarith)
            (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
          (T' := 5 * B) (S' := 20 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
        have hneg := evalBound_weaken
          (ebEqVal hmod (evalBound_cNat 1 e4) (S := 24 * B) (by linarith)
            (by dsimp only [valSize]; linarith) (by linarith))
          (T' := 6 * B) (S' := 24 * B) (by linarith) (Nat.le_refl _)
        have hxor := ebXorB hwire hneg (S := 60 * B) (by linarith) (by linarith) (by linarith)
        have hinner := ebIfFalseS (t := .cBool true) (S := 60 * B) hc1 (by simp [h1c, Val.asBool]) hxor
        have ht := ebIfFalseS (t := .cBool false) (S := 60 * B) hc0 (by simp [h0c, Val.asBool]) hinner
        have hev : (decodePureOut outCode).eval vals =
            xor (vals.getD ((outCode - 2) / 2) false) (decide ((outCode - 2) % 2 = 1)) := by
          simp [decodePureOut, h0c, h1c, PureOut.eval]
        rw [hev]
        have hdec_eq : decide (Val.nat ((outCode - 2) % 2) = Val.nat 1) =
            decide ((outCode - 2) % 2 = 1) := by simp
        rw [hdec_eq] at ht
        exact evalBound_weaken ht (by linarith) (Nat.le_refl _)
  exact evalBound_weaken (ebLetS hout_var htail) (by linarith) (Nat.le_refl _)

/-- `EvalBound` specification of `evalCircuitCodeProg`. -/
theorem evalCircuitCodeProg_evalBound (n s code : Nat) (z : Word) :
    EvalBound evalCircuitCodeProg [.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))]
      (.bool (evalCircuitCode n s code z))
      ((s + 2) * (60 * (Nat.size code + n + s + z.length + 20)))
      (60 * (Nat.size code + n + s + z.length + 20)) := by
  let arg := Val.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))
  set B := Nat.size code + n + s + z.length + 20 with hBdef
  set W := n + s with hWdef
  set R := 16 * W * W with hRdef
  have h16 : Nat.size 16 = 5 := by decide
  have h2 : Nat.size 2 = 2 := by decide
  have h1 : Nat.size 1 = 1 := by decide
  have h0 : Nat.size 0 = 0 := by decide
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hs_sz : Nat.size s ≤ s := nat_size_le_self s
  have hW_sz : Nat.size W ≤ W := nat_size_le_self W
  have hns_sz : Nat.size (n + s) ≤ n + s := nat_size_le_self (n + s)
  have h16W_sz : Nat.size (16 * W) ≤ W + 5 := by have := nat_size_mul_le 16 W; omega
  have hRraw_sz : Nat.size (16 * W * W) ≤ 2 * W + 5 := by
    have := nat_size_mul_le (16 * W) W; omega
  have hR_sz : Nat.size R ≤ 2 * W + 5 := hRraw_sz
  have harg_sz : valSize arg ≤ B := by
    have : valSize arg = Nat.size n + 1 + (Nat.size s + 1) + 1 +
        (Nat.size code + 1 + (z.length + 1) + 1) + 1 := by simp [arg, valSize]
    linarith
  let e0 : List Val := [arg]
  have he0_sz : envSize e0 ≤ B := by
    have : envSize e0 = valSize arg := by simp [e0, envSize]
    linarith
  have hf_p := ebFst (ebVar 0 e0 arg) (S := 4 * B) (by linarith)
    (by dsimp only [valSize]; linarith)
  have hfn := ebFst hf_p (S := 4 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hfs := ebSnd hf_p (S := 4 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hw_eb := evalBound_weaken
    (ebAdd hfn hfs (S := 60 * B) (by linarith) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith))
    (T' := 6 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let e1 : List Val := .nat W :: e0
  have he1_sz : envSize e1 ≤ 3 * B := by
    have : envSize e1 = Nat.size W + 1 + envSize e0 := by simp [e1, envSize, valSize]
    linarith
  have h16w := ebMul (evalBound_cNat 16 e1) (ebVar 0 e1 (.nat W)) (S := 8 * B)
    (by linarith) (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hr_eb := evalBound_weaken
    (ebMul h16w (ebVar 0 e1 (.nat W)) (S := 60 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 6 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let e2 : List Val := .nat R :: e1
  have he2_sz : envSize e2 ≤ 6 * B := by
    have : envSize e2 = Nat.size R + 1 + envSize e1 := by simp [e2, envSize, valSize]
    linarith
  let Inv : Nat → Val → Prop := fun idx acc =>
    let st := evalCircuitCodeLoop W idx code z
    acc = .pair (.nat st.1) (.word st.2)
  have hbf := ebFst (ebVar 2 e2 arg) (S := 10 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hbound := evalBound_weaken
    (ebSnd hbf (S := 10 * B) (by linarith) (by dsimp only [valSize]; linarith))
    (T' := 4 * B) (S' := 10 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hinit := evalBound_weaken
    (ebSnd (ebVar 2 e2 arg) (S := 10 * B) (by linarith) (by dsimp only [valSize]; linarith))
    (T' := 4 * B) (S' := 10 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hloop := ebForLoopS (T_step := 60 * B) (S_step := 60 * B) Inv hbound hinit rfl
    (by linarith) (by linarith)
    (fun idx acc hlt hacc => by
      dsimp only [Inv] at hacc
      subst hacc
      obtain ⟨hst1, hst2⟩ := evalCircuitCodeLoop_bounds W idx code z
      have hidx_sz : Nat.size idx ≤ s := le_trans (nat_size_le_self idx) (Nat.le_of_lt hlt)
      refine ⟨_, _, evalCircuitCodeBodyProg_evalBound n s code idx z _ hlt hst1 hst2, ?_,
        by dsimp only [valSize]; linarith⟩
      dsimp only [Inv]
      rw [evalCircuitCodeLoop_succ_right])
  obtain ⟨vf, hvf, hloop_eb⟩ := hloop
  dsimp only [Inv] at hvf
  subst hvf
  obtain ⟨hfin1, hfin2⟩ := evalCircuitCodeLoop_bounds W s code z
  have htail := evalCircuitCodeTailProg_evalBound n s code
    (evalCircuitCodeLoop W s code z).1 z (evalCircuitCodeLoop W s code z).2 hfin1 hfin2
  have hfull := ebLetS hw_eb (ebLetS hr_eb (ebLetS hloop_eb htail))
  refine evalBound_weaken hfull ?_ (Nat.le_refl _)
  have hm : (s + 2) * (60 * B) = 60 * B + 60 * B + s * (60 * B) := by ring
  linarith

/-- Closed 1-arg `WordProg` on `.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word u))`
computing `.bool (matchesPrefix n s code u)`. -/
def matchesPrefixProg : WordProg :=
  .letIn (.binOp .subN (.unOp .pow2Nat (.unOp .fstOp (.unOp .fstOp (.var 0)))) (.cNat 1))
    (.forLoop (.unOp .wordLen (.unOp .sndOp (.unOp .sndOp (.var 1)))) (.cBool true)
      (.binOp .andB (.var 0)
        (.binOp .eqVal
          (.call1 evalCircuitCodeProg
            (.mkPair (.unOp .fstOp (.var 3))
              (.mkPair (.unOp .fstOp (.unOp .sndOp (.var 3)))
                (.unOp .natToWordOp (.binOp .addN (.var 2) (.var 1))))))
          (.binOp .getBit (.unOp .sndOp (.unOp .sndOp (.var 3))) (.var 1)))))

/-- `EvalBound` specification of `matchesPrefixProg` when `u.length ≤ 2 ^ n`. -/
theorem matchesPrefixProg_evalBound (n s code : Nat) (u : Prefix) (hu : u.length ≤ 2 ^ n) :
    EvalBound matchesPrefixProg [.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word u))]
      (.bool (matchesPrefix n s code u))
      ((u.length + 1) * ((s + 2) * (160 * (Nat.size code + n + s + u.length + 20))))
      (160 * (Nat.size code + n + s + u.length + 20)) := by
  let arg := Val.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word u))
  set B := Nat.size code + n + s + u.length + 20 with hBdef
  have h1 : Nat.size 1 = 1 := by decide
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hs_sz : Nat.size s ≤ s := nat_size_le_self s
  have hu_sz : Nat.size u.length ≤ u.length := nat_size_le_self u.length
  have hst_sz : Nat.size (sliceStart n) ≤ n + 1 := by
    have : sliceStart n < 2 ^ (n + 1) := by
      unfold sliceStart
      have := @Nat.one_le_two_pow n
      rw [Nat.pow_succ, Nat.mul_two]; omega
    exact nat_size_le_of_lt_two_pow this
  have hst_eq : 2 ^ n - 1 = sliceStart n := rfl
  have hpow2_sz : Nat.size (2 ^ n) = n + 1 := nat_size_pow2 n
  have harg_sz : valSize arg ≤ B := by
    have : valSize arg = Nat.size n + 1 + (Nat.size s + 1) + 1 +
        (Nat.size code + 1 + (u.length + 1) + 1) + 1 := by simp [arg, valSize]
    linarith
  let e0 : List Val := [arg]
  have he0_sz : envSize e0 ≤ B := by
    have : envSize e0 = valSize arg := by simp [e0, envSize]
    linarith
  have hf_p := ebFst (ebVar 0 e0 arg) (S := 6 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hfn := ebFst hf_p (S := 6 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hpow := ebPow2 hfn (S := 8 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hst_raw := ebSub hpow (evalBound_cNat 1 e0) (S := 160 * B) (by linarith)
    (by dsimp only [valSize]; linarith)
    (by dsimp only [valSize]; rw [hst_eq]; linarith)
  have hst : EvalBound (.binOp .subN (.unOp .pow2Nat (.unOp .fstOp (.unOp .fstOp (.var 0)))) (.cNat 1))
      e0 (.nat (sliceStart n)) (6 * B) (160 * B) :=
    evalBound_weaken hst_raw (by dsimp only [valSize]; rw [hst_eq]; linarith) (Nat.le_refl _)
  let e1 : List Val := .nat (sliceStart n) :: e0
  have he1_sz : envSize e1 ≤ 4 * B := by
    have : envSize e1 = Nat.size (sliceStart n) + 1 + envSize e0 := by simp [e1, envSize, valSize]
    linarith
  have hs_p := ebSnd (ebVar 1 e1 arg) (S := 8 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hsu := ebSnd hs_p (S := 8 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hbound : EvalBound (.unOp .wordLen (.unOp .sndOp (.unOp .sndOp (.var 1))))
      e1 (.nat u.length) (6 * B) (10 * B) :=
    evalBound_weaken
      (ebWordLen hsu (S := 10 * B) (by linarith) (by dsimp only [valSize]; linarith))
      (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hinit := evalBound_cBool true e1
  let Inv : Nat → Val → Prop := fun idx acc =>
    acc = .bool (matchesPrefix n s code (u.take idx))
  have hloop := ebForLoopS (T_step := (s + 2) * (160 * B)) (S_step := 160 * B)
    Inv hbound hinit (by simp [Inv]) (by linarith) (by linarith)
    (fun idx acc hlt hacc => by
      dsimp only [Inv] at hacc
      subst hacc
      have hidx_lt : idx < 2 ^ n := lt_of_lt_of_le hlt hu
      have hidx_sz : Nat.size idx ≤ u.length := le_trans (nat_size_le_self idx) (Nat.le_of_lt hlt)
      have hw_len : (natToWord (sliceStart n + idx)).length = n :=
        natToWord_sliceStart_add_length n idx hidx_lt
      have hsum_sz : Nat.size (sliceStart n + idx) ≤ n + 1 := by
        have : sliceStart n + idx < 2 ^ (n + 1) := by
          have := sliceStart_add_two_pow n
          unfold sliceEnd at this; omega
        exact nat_size_le_of_lt_two_pow this
      let f0 : List Val := .bool (matchesPrefix n s code (u.take idx)) :: .nat idx :: e1
      have hf0_sz : envSize f0 ≤ 6 * B := by
        have : envSize f0 = 1 + (Nat.size idx + 1 + envSize e1) := by simp [f0, envSize, valSize]
        linarith
      have hsum := ebAdd (ebVar 2 f0 (.nat (sliceStart n))) (ebVar 1 f0 (.nat idx)) (S := 12 * B)
        (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
        (by dsimp only [valSize]; linarith)
      have hword : EvalBound (.unOp .natToWordOp (.binOp .addN (.var 2) (.var 1))) f0
          (.word (natToWord (sliceStart n + idx))) (6 * B) (14 * B) :=
        evalBound_weaken
          (ebNatToWord hsum (S := 14 * B) (by linarith) (by dsimp only [valSize]; rw [hw_len]; linarith))
          (by dsimp only [valSize]; rw [hw_len]; linarith) (Nat.le_refl _)
      have hf_snd := ebSnd (ebVar 3 f0 arg) (S := 12 * B) (by linarith) (by dsimp only [valSize]; linarith)
      have hf_code := ebFst hf_snd (S := 12 * B) (by linarith) (by dsimp only [valSize]; linarith)
      have harg2 : EvalBound
          (.mkPair (.unOp .fstOp (.unOp .sndOp (.var 3)))
            (.unOp .natToWordOp (.binOp .addN (.var 2) (.var 1)))) f0
          (.pair (.nat code) (.word (natToWord (sliceStart n + idx)))) (12 * B) (20 * B) :=
        evalBound_weaken
          (ebPairS hf_code hword (S := 20 * B) (by linarith)
            (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; rw [hw_len]; linarith))
          (by dsimp only [valSize]; rw [hw_len]; linarith) (Nat.le_refl _)
      have hf_ns := ebFst (ebVar 3 f0 arg) (S := 12 * B) (by linarith) (by dsimp only [valSize]; linarith)
      have harg : EvalBound
          (.mkPair (.unOp .fstOp (.var 3))
            (.mkPair (.unOp .fstOp (.unOp .sndOp (.var 3)))
              (.unOp .natToWordOp (.binOp .addN (.var 2) (.var 1))))) f0
          (.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word (natToWord (sliceStart n + idx)))))
          (18 * B) (28 * B) :=
        evalBound_weaken
          (ebPairS hf_ns harg2 (S := 28 * B) (by linarith)
            (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; rw [hw_len]; linarith))
          (by dsimp only [valSize]; rw [hw_len]; linarith) (Nat.le_refl _)
      have hB_le : Nat.size code + n + s + (natToWord (sliceStart n + idx)).length + 20 ≤ 2 * B := by
        rw [hw_len]; linarith
      have h120_le : 60 * (Nat.size code + n + s + (natToWord (sliceStart n + idx)).length + 20) ≤ 120 * B := by
        linarith
      have hcall : EvalBound
          (.call1 evalCircuitCodeProg
            (.mkPair (.unOp .fstOp (.var 3))
              (.mkPair (.unOp .fstOp (.unOp .sndOp (.var 3)))
                (.unOp .natToWordOp (.binOp .addN (.var 2) (.var 1)))))) f0
          (.bool (evalCircuitCode n s code (natToWord (sliceStart n + idx))))
          (18 * B + (s + 2) * (120 * B) + 1) (126 * B) :=
        evalBound_weaken
          (ebCallS harg (evalCircuitCodeProg_evalBound n s code (natToWord (sliceStart n + idx)))
            (S := 126 * B) (by linarith) (by linarith))
          (by have := Nat.mul_le_mul_left (s + 2) h120_le; linarith) (Nat.le_refl _)
      have hf_u := ebSnd hf_snd (S := 12 * B) (by linarith) (by dsimp only [valSize]; linarith)
      have hget : EvalBound (.binOp .getBit (.unOp .sndOp (.unOp .sndOp (.var 3))) (.var 1)) f0
          (.bool (u.getD idx false)) (6 * B) (14 * B) :=
        evalBound_weaken
          (ebGetBit hf_u (ebVar 1 f0 (.nat idx)) (S := 14 * B) (by linarith)
            (by dsimp only [valSize]; linarith) (by linarith))
          (by dsimp only [valSize]; linarith) (Nat.le_refl _)
      have heqv := evalBound_weaken
        (ebEqVal hcall hget (S := 128 * B) (by linarith) (by dsimp only [valSize]; linarith) (by linarith))
        (T' := 25 * B + (s + 2) * (120 * B)) (S' := 128 * B) (by linarith) (Nat.le_refl _)
      have hbody := ebAndB
        (ebVar 0 f0 (.bool (matchesPrefix n s code (u.take idx)))) heqv (S := 160 * B)
        (by dsimp only [valSize]; linarith) (by linarith) (by linarith)
      refine ⟨_, _, hbody, ?_, ?_⟩
      · dsimp only [Inv]
        have htake : u.take (idx + 1) = u.take idx ++ [u.getD idx false] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt]
          simp [List.getD_eq_getElem?_getD, hlt]
        rw [htake, matchesPrefix_append_singleton, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
        congr 1; congr 1
        cases evalCircuitCode n s code (natToWord (sliceStart n + idx)) <;>
          cases u.getD idx false <;> decide
      · have hmul2 : (s + 2) * (160 * B) = (s + 2) * (120 * B) + (s + 2) * (40 * B) := by ring
        have h80 : 80 * B ≤ (s + 2) * (40 * B) := by
          have := Nat.mul_le_mul_right (40 * B) (by omega : 2 ≤ s + 2); linarith
        dsimp only [valSize]
        linarith)
  obtain ⟨vf, hvf, hloop_eb⟩ := hloop
  dsimp only [Inv] at hvf
  rw [List.take_length] at hvf
  subst hvf
  have hfull := ebLetS hst hloop_eb
  refine evalBound_weaken hfull ?_ (Nat.le_refl _)
  have hmul : (u.length + 1) * ((s + 2) * (160 * B)) =
      (s + 2) * (160 * B) + u.length * ((s + 2) * (160 * B)) := by ring
  have hge : 160 * B ≤ (s + 2) * (160 * B) := Nat.le_mul_of_pos_left _ (by omega)
  linarith

/-- Closed 1-arg `WordProg` on `.pair (.pair (.nat n) (.nat s)) (.word u)` computing
`.nat (sliceMatchCount n s u)`. -/
def sliceMatchCountProg : WordProg :=
  .letIn (.call1 circuitCodeBoundProg (.unOp .fstOp (.var 0)))
    (.forLoop (.var 0) (.cNat 0)
      (.ifThenElse
        (.call1 matchesPrefixProg
          (.mkPair (.unOp .fstOp (.var 3)) (.mkPair (.var 1) (.unOp .sndOp (.var 3)))))
        (.binOp .addN (.var 0) (.cNat 1))
        (.var 0)))

/-- `EvalBound` specification of `sliceMatchCountProg` when `u.length ≤ 2 ^ n`. -/
theorem sliceMatchCountProg_evalBound (n s : Nat) (u : Prefix) (hu : u.length ≤ 2 ^ n) :
    EvalBound sliceMatchCountProg [.pair (.pair (.nat n) (.nat s)) (.word u)]
      (.nat (sliceMatchCount n s u))
      ((circuitCodeBound n s + 2) *
        ((u.length + 1) * ((s + 2) * (360 * (Nat.size (circuitCodeBound n s) + n + s + u.length + 30)))))
      (360 * (Nat.size (circuitCodeBound n s) + n + s + u.length + 30)) := by
  let arg := Val.pair (.pair (.nat n) (.nat s)) (.word u)
  generalize hM_eq : circuitCodeBound n s = M
  set B := Nat.size M + n + s + u.length + 30 with hB_eq
  have h1 : Nat.size 1 = 1 := by decide
  have h0 : Nat.size 0 = 0 := by decide
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hs_sz : Nat.size s ≤ s := nat_size_le_self s
  have hW_sz : Nat.size (n + s) ≤ n + s := nat_size_le_self (n + s)
  have harg_sz : valSize arg ≤ B := by
    have : valSize arg = Nat.size n + 1 + (Nat.size s + 1) + 1 + (u.length + 1) + 1 := by
      simp [arg, valSize]
    linarith
  have hcb_sz_ge : s * (2 * Nat.size (n + s) + 6) ≤ 8 * (Nat.size M + n + s + 10) := by
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hns1 : 1 ≤ n + s := by omega
      have h16 : 16 * (n + s) * (n + s) ≥ 2 ^ (2 * Nat.size (n + s) + 2) := by
        have hlb : 2 ^ (Nat.size (n + s) - 1) ≤ n + s := two_pow_size_sub_one_le hns1
        calc 2 ^ (2 * Nat.size (n + s) + 2)
            = 16 * (2 ^ (Nat.size (n + s) - 1) * 2 ^ (Nat.size (n + s) - 1)) := by
                have hsp : 1 ≤ Nat.size (n + s) := Nat.size_pos.mpr hns1
                have heq : 2 * Nat.size (n + s) + 2 = 4 + (Nat.size (n + s) - 1) + (Nat.size (n + s) - 1) := by omega
                rw [heq, Nat.pow_add, Nat.pow_add]; norm_num; ring
          _ ≤ 16 * ((n + s) * (n + s)) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul hlb hlb)
          _ = 16 * (n + s) * (n + s) := by ring
      have hM_ge : 2 ^ (s * (2 * Nat.size (n + s) + 2)) ≤ M := by
        rw [← hM_eq]; dsimp only [circuitCodeBound, gateRadix]
        calc 2 ^ (s * (2 * Nat.size (n + s) + 2))
            = (2 ^ (2 * Nat.size (n + s) + 2)) ^ s := by rw [← Nat.pow_mul, Nat.mul_comm]
          _ ≤ (16 * (n + s) * (n + s)) ^ s := Nat.pow_le_pow_left h16 s
          _ ≤ (2 + 2 * (n + s)) * (16 * (n + s) * (n + s)) ^ s := Nat.le_mul_of_pos_left _ (by omega)
      have hM_lt : M < 2 ^ Nat.size M := Nat.lt_size_self M
      have hexp : s * (2 * Nat.size (n + s) + 2) < Nat.size M :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hM_ge hM_lt)
      have hsplit : s * (2 * Nat.size (n + s) + 6) = s * (2 * Nat.size (n + s) + 2) + 4 * s := by ring
      linarith
  let e0 : List Val := [arg]
  have he0_sz : envSize e0 ≤ B := by
    have : envSize e0 = valSize arg := by simp [e0, envSize]
    linarith
  have hcb_arg := ebFst (ebVar 0 e0 arg) (S := 6 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hcb_320 : 32 * (s * (2 * Nat.size (n + s) + 6) + Nat.size n + Nat.size s + 20) ≤ 340 * B := by
    linarith
  have hcb_spec := circuitCodeBoundProg_evalBound n s
  rw [hM_eq] at hcb_spec
  have hcb : EvalBound (.call1 circuitCodeBoundProg (.unOp .fstOp (.var 0))) e0 (.nat M)
      (4 * B + (s + 2) * (340 * B)) (360 * B) :=
    evalBound_weaken
      (ebCallS hcb_arg hcb_spec (S := 360 * B) (by linarith) (by linarith))
      (by have := Nat.mul_le_mul_left (s + 2) hcb_320; dsimp only [valSize]; linarith)
      (Nat.le_refl _)
  let e1 : List Val := .nat M :: e0
  have he1_sz : envSize e1 ≤ 4 * B := by
    have : envSize e1 = Nat.size M + 1 + envSize e0 := by simp [e1, envSize, valSize]
    linarith
  let Inv : Nat → Val → Prop := fun idx acc =>
    acc = .nat (((List.range idx).filter fun code => matchesPrefix n s code u).length)
  have hloop := ebForLoopS (T_step := (u.length + 1) * ((s + 2) * (360 * B)))
    (S_step := 360 * B) Inv (ebVar 0 e1 (.nat M)) (evalBound_cNat 0 e1) (by simp [Inv])
    (by dsimp only [valSize]; linarith) (by linarith)
    (fun idx acc hlt hacc => by
      dsimp only [Inv] at hacc
      subst hacc
      generalize hcnt_eq : ((List.range idx).filter fun code => matchesPrefix n s code u).length = cnt
      have hcnt_le : cnt ≤ M := by
        rw [← hcnt_eq]
        have h1 := List.length_filter_le (fun code => matchesPrefix n s code u) (List.range idx)
        rw [List.length_range] at h1; omega
      have hcnt_sz : Nat.size cnt ≤ Nat.size M := Nat.size_le_size hcnt_le
      have hcnt1_sz : Nat.size (cnt + 1) ≤ Nat.size M + 2 := by
        have := nat_size_add_le cnt 1; omega
      have hidx_sz : Nat.size idx ≤ Nat.size M := Nat.size_le_size (Nat.le_of_lt hlt)
      let f0 : List Val := .nat cnt :: .nat idx :: e1
      have hf0_sz : envSize f0 ≤ 6 * B := by
        have : envSize f0 = Nat.size cnt + 1 + (Nat.size idx + 1 + envSize e1) := by
          simp [f0, envSize, valSize]
        linarith
      have hf_u := ebSnd (ebVar 3 f0 arg) (S := 12 * B) (by linarith) (by dsimp only [valSize]; linarith)
      have harg2 : EvalBound (.mkPair (.var 1) (.unOp .sndOp (.var 3))) f0
          (.pair (.nat idx) (.word u)) (6 * B) (14 * B) :=
        evalBound_weaken
          (ebPairS (ebVar 1 f0 (.nat idx)) hf_u (S := 14 * B)
            (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
            (by dsimp only [valSize]; linarith))
          (by dsimp only [valSize]; linarith) (Nat.le_refl _)
      have hf_ns := ebFst (ebVar 3 f0 arg) (S := 12 * B) (by linarith) (by dsimp only [valSize]; linarith)
      have harg : EvalBound
          (.mkPair (.unOp .fstOp (.var 3)) (.mkPair (.var 1) (.unOp .sndOp (.var 3)))) f0
          (.pair (.pair (.nat n) (.nat s)) (.pair (.nat idx) (.word u))) (12 * B) (20 * B) :=
        evalBound_weaken
          (ebPairS hf_ns harg2 (S := 20 * B) (by linarith)
            (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
          (by dsimp only [valSize]; linarith) (Nat.le_refl _)
      have hBsub : Nat.size idx + n + s + u.length + 20 ≤ B := by linarith
      have h160 : 160 * (Nat.size idx + n + s + u.length + 20) ≤ 160 * B := Nat.mul_le_mul_left 160 hBsub
      have hTsub : (u.length + 1) * ((s + 2) * (160 * (Nat.size idx + n + s + u.length + 20))) ≤
          (u.length + 1) * ((s + 2) * (160 * B)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h160)
      have hcall : EvalBound
          (.call1 matchesPrefixProg
            (.mkPair (.unOp .fstOp (.var 3)) (.mkPair (.var 1) (.unOp .sndOp (.var 3))))) f0
          (.bool (matchesPrefix n s idx u))
          (12 * B + (u.length + 1) * ((s + 2) * (160 * B)) + 1) (360 * B) :=
        evalBound_weaken
          (ebCallS harg (matchesPrefixProg_evalBound n s idx u hu) (S := 360 * B) (by linarith) (by linarith))
          (by linarith) (Nat.le_refl _)
      have h200 : 200 * B ≤ (u.length + 1) * ((s + 2) * (200 * B)) :=
        le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
      have h360 : (u.length + 1) * ((s + 2) * (360 * B)) =
          (u.length + 1) * ((s + 2) * (160 * B)) + (u.length + 1) * ((s + 2) * (200 * B)) := by ring
      cases hm : matchesPrefix n s idx u with
      | true =>
          have hadd : EvalBound (.binOp .addN (.var 0) (.cNat 1)) f0 (.nat (cnt + 1)) (4 * B) (360 * B) :=
            evalBound_weaken
              (ebAdd (ebVar 0 f0 (.nat cnt)) (evalBound_cNat 1 f0) (S := 360 * B)
                (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
                (by dsimp only [valSize]; linarith))
              (by dsimp only [valSize]; linarith) (Nat.le_refl _)
          have hif := ebIfTrueS (e := .var 0) (S := 360 * B) hcall (by simp [Val.asBool, hm]) hadd
          refine ⟨_, _, hif, ?_, by dsimp only [valSize]; linarith⟩
          simp [Inv, List.range_succ, List.filter_append, hm, hcnt_eq]
      | false =>
          have hv0 := evalBound_weaken (ebVar 0 f0 (.nat cnt)) (Nat.le_refl _) (S' := 360 * B)
            (by dsimp only [valSize]; linarith)
          have hif := ebIfFalseS (t := .binOp .addN (.var 0) (.cNat 1)) (S := 360 * B) hcall
            (by simp [Val.asBool, hm]) hv0
          refine ⟨_, _, hif, ?_, by dsimp only [valSize]; linarith⟩
          simp [Inv, List.range_succ, List.filter_append, hm, hcnt_eq])
  obtain ⟨vf, hvf, hloop_eb⟩ := hloop
  dsimp only [Inv] at hvf
  subst hvf
  have hfull := ebLetS hcb hloop_eb
  have hmc : sliceMatchCount n s u =
      ((List.range M).filter fun code => matchesPrefix n s code u).length := by
    unfold sliceMatchCount; rw [hM_eq]
  rw [hmc]
  refine evalBound_weaken hfull ?_ (Nat.le_refl _)
  have hcb_T : (s + 2) * (340 * B) + 20 * B ≤ (s + 2) * (360 * B) := by
    have : (s + 2) * (360 * B) = (s + 2) * (340 * B) + (s + 2) * (20 * B) := by ring
    have := Nat.le_mul_of_pos_left (20 * B) (by omega : 0 < s + 2)
    linarith
  have hmul : (M + 2) * ((u.length + 1) * ((s + 2) * (360 * B))) =
      2 * ((u.length + 1) * ((s + 2) * (360 * B))) + M * ((u.length + 1) * ((s + 2) * (360 * B))) := by ring
  have hge : (s + 2) * (360 * B) ≤ (u.length + 1) * ((s + 2) * (360 * B)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [valSize]
  linarith

/-- One rational-accumulation step of the Borel–Cantelli martingale at slice `k` on prefix `w`. -/
def bcRatStep (s : Nat → Nat) (k : Nat) (w : Prefix) (acc : Nat × Nat) : Nat × Nat :=
  if k < 5 then
    let td := 2 ^ (k + 1)
    (acc.1 * td + acc.2, acc.2 * td)
  else
    let u := slicePrefix k w
    let cnt := sliceMatchCount k (s k) u
    let M := circuitCodeBound k (s k)
    let tn := 2 ^ u.length * cnt
    let td := 2 ^ (k + 1) * M
    (acc.1 * td + tn * acc.2, acc.2 * td)

/-- Exact rational accumulator for the first `m` slice terms `0 .. m - 1` of `bcPartial`. -/
def bcRatAcc (s : Nat → Nat) (w : Prefix) : Nat → Nat × Nat
  | 0 => (0, 1)
  | m + 1 => bcRatStep s m w (bcRatAcc s w m)

private theorem bcRatStep_spec (s : Nat → Nat) (k : Nat) (w : Prefix) (acc : Nat × Nat)
    (hden : 0 < acc.2) :
    0 < (bcRatStep s k w acc).2 ∧
    ((bcRatStep s k w acc).1 : ℚ) / ((bcRatStep s k w acc).2 : ℚ) =
      (acc.1 : ℚ) / (acc.2 : ℚ) + sliceMartingale k (s k) w / (2 ^ (k + 1) : ℚ) := by
  unfold bcRatStep
  split_ifs with h5
  · refine ⟨Nat.mul_pos hden Nat.one_le_two_pow, ?_⟩
    have hq1 : (acc.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq2 : ((2 ^ (k + 1) : Nat) : ℚ) ≠ 0 := by positivity
    simp only [sliceMartingale, h5, ↓reduceIte]
    push_cast
    rw [div_add_div _ _ hq1 (by positivity : (2 : ℚ) ^ (k + 1) ≠ 0)]
    ring
  · have hMpos : 0 < circuitCodeBound k (s k) := circuitCodeBound_pos k (s k) (Or.inl (by omega))
    have htd : 0 < 2 ^ (k + 1) * circuitCodeBound k (s k) := Nat.mul_pos Nat.one_le_two_pow hMpos
    refine ⟨Nat.mul_pos hden htd, ?_⟩
    have hq1 : (acc.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqM : (circuitCodeBound k (s k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq2 : ((2 : ℚ) ^ (k + 1)) ≠ 0 := by positivity
    simp only [sliceMartingale, h5, ↓reduceIte]
    have hdiv : ((2 ^ (slicePrefix k w).length * sliceMatchCount k (s k) (slicePrefix k w) : Nat) : ℚ) /
        (circuitCodeBound k (s k) : ℚ) / (2 : ℚ) ^ (k + 1) =
        ((2 ^ (slicePrefix k w).length * sliceMatchCount k (s k) (slicePrefix k w) : Nat) : ℚ) /
        (((2 ^ (k + 1) * circuitCodeBound k (s k) : Nat) : ℚ)) := by
      rw [div_div]; push_cast; ring
    rw [hdiv, div_add_div _ _ hq1 (Nat.cast_ne_zero.mpr (by omega))]
    push_cast
    ring

private theorem bcRatAcc_spec (s : Nat → Nat) (w : Prefix) :
    ∀ m : Nat,
      0 < (bcRatAcc s w m).2 ∧
      ((bcRatAcc s w m).1 : ℚ) / ((bcRatAcc s w m).2 : ℚ) =
        ((List.range m).map fun k => sliceMartingale k (s k) w / (2 ^ (k + 1) : ℚ)).sum
  | 0 => ⟨Nat.one_pos, by simp [bcRatAcc]⟩
  | m + 1 => by
      obtain ⟨hd, hq⟩ := bcRatAcc_spec s w m
      obtain ⟨hd', hq'⟩ := bcRatStep_spec s m w (bcRatAcc s w m) hd
      refine ⟨hd', ?_⟩
      rw [bcRatAcc, hq', hq, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]

private theorem bcRatAcc_num_le (s : Nat → Nat) (w : Prefix) :
    ∀ m : Nat, (bcRatAcc s w m).1 ≤ m * 2 ^ w.length * (bcRatAcc s w m).2
  | 0 => by simp [bcRatAcc]
  | m + 1 => by
      have ih := bcRatAcc_num_le s w m
      unfold bcRatAcc bcRatStep
      split_ifs with h5
      · dsimp only
        have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
        have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
        have hm1 : (bcRatAcc s w m).1 * 2 ^ (m + 1) ≤
            m * 2 ^ w.length * (bcRatAcc s w m).2 * 2 ^ (m + 1) :=
          Nat.mul_le_mul_right _ ih
        have hm2 : (bcRatAcc s w m).2 ≤ 2 ^ w.length * ((bcRatAcc s w m).2 * 2 ^ (m + 1)) := by
          calc (bcRatAcc s w m).2 = 1 * ((bcRatAcc s w m).2 * 1) := by ring
            _ ≤ 2 ^ w.length * ((bcRatAcc s w m).2 * 2 ^ (m + 1)) :=
                Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
        have heq : (m + 1) * 2 ^ w.length * ((bcRatAcc s w m).2 * 2 ^ (m + 1)) =
            m * 2 ^ w.length * (bcRatAcc s w m).2 * 2 ^ (m + 1) +
            2 ^ w.length * ((bcRatAcc s w m).2 * 2 ^ (m + 1)) := by ring
        omega
      · dsimp only
        set u := slicePrefix m w
        set cnt := sliceMatchCount m (s m) u
        set M := circuitCodeBound m (s m)
        have hu_le : u.length ≤ w.length := by
          unfold u slicePrefix
          have h1 : (w.take (sliceEnd m)).length ≤ w.length := by simp [List.length_take]
          rw [List.length_drop]; omega
        have hcnt_le : cnt ≤ M := sliceMatchCount_le_bound m (s m) u
        have hpow_le : 2 ^ u.length ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) hu_le
        have h2m : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
        have htn_le : 2 ^ u.length * cnt ≤ 2 ^ w.length * (2 ^ (m + 1) * M) := by
          calc 2 ^ u.length * cnt ≤ 2 ^ w.length * (1 * M) := by
                rw [Nat.one_mul]; exact Nat.mul_le_mul hpow_le hcnt_le
            _ ≤ 2 ^ w.length * (2 ^ (m + 1) * M) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2m)
        have hm1 : (bcRatAcc s w m).1 * (2 ^ (m + 1) * M) ≤
            m * 2 ^ w.length * (bcRatAcc s w m).2 * (2 ^ (m + 1) * M) :=
          Nat.mul_le_mul_right _ ih
        have hm2 : 2 ^ u.length * cnt * (bcRatAcc s w m).2 ≤
            2 ^ w.length * ((bcRatAcc s w m).2 * (2 ^ (m + 1) * M)) := by
          calc 2 ^ u.length * cnt * (bcRatAcc s w m).2
              ≤ 2 ^ w.length * (2 ^ (m + 1) * M) * (bcRatAcc s w m).2 :=
                Nat.mul_le_mul_right _ htn_le
            _ = 2 ^ w.length * ((bcRatAcc s w m).2 * (2 ^ (m + 1) * M)) := by ring
        have heq : (m + 1) * 2 ^ w.length * ((bcRatAcc s w m).2 * (2 ^ (m + 1) * M)) =
            m * 2 ^ w.length * (bcRatAcc s w m).2 * (2 ^ (m + 1) * M) +
            2 ^ w.length * ((bcRatAcc s w m).2 * (2 ^ (m + 1) * M)) := by ring
        omega

private theorem bcRatAcc_den_size_le (s : Nat → Nat) (w : Prefix) (D : Nat) :
    ∀ m : Nat, (∀ k < m, k + 2 + Nat.size (circuitCodeBound k (s k)) ≤ D) →
      Nat.size (bcRatAcc s w m).2 ≤ m * D + 1
  | 0, _ => by simp [bcRatAcc]
  | m + 1, hD => by
      have ih := bcRatAcc_den_size_le s w D m (fun k hk => hD k (Nat.lt_succ_of_lt hk))
      have hmD := hD m (Nat.lt_succ_self m)
      have h2m : Nat.size (2 ^ (m + 1)) = m + 2 := nat_size_pow2 (m + 1)
      unfold bcRatAcc bcRatStep
      split_ifs with h5
      · dsimp only
        have hm := nat_size_mul_le (bcRatAcc s w m).2 (2 ^ (m + 1))
        have hsplit : (m + 1) * D + 1 = m * D + 1 + D := by ring
        omega
      · dsimp only
        have hm1 := nat_size_mul_le (2 ^ (m + 1)) (circuitCodeBound m (s m))
        have hm2 := nat_size_mul_le (bcRatAcc s w m).2 (2 ^ (m + 1) * circuitCodeBound m (s m))
        have hsplit : (m + 1) * D + 1 = m * D + 1 + D := by ring
        omega

private def bcStepSmallProg : WordProg :=
  .letIn (.unOp .pow2Nat (.binOp .addN (.var 0) (.cNat 1)))
    (.mkPair
      (.binOp .addN
        (.binOp .mulN (.unOp .fstOp (.unOp .sndOp (.var 2))) (.var 0))
        (.unOp .sndOp (.unOp .sndOp (.var 2))))
      (.binOp .mulN (.unOp .sndOp (.unOp .sndOp (.var 2))) (.var 0)))

private def bcStepLargeTailProg : WordProg :=
  .letIn (.binOp .mulN (.unOp .pow2Nat (.unOp .wordLen (.var 2))) (.var 1))
    (.letIn (.binOp .mulN (.unOp .pow2Nat (.binOp .addN (.var 5) (.cNat 1))) (.var 1))
      (.mkPair
        (.binOp .addN
          (.binOp .mulN (.unOp .fstOp (.unOp .sndOp (.var 7))) (.var 0))
          (.binOp .mulN (.var 1) (.unOp .sndOp (.unOp .sndOp (.var 7)))))
        (.binOp .mulN (.unOp .sndOp (.unOp .sndOp (.var 7))) (.var 0))))

private def bcStepLargeProg (sProg : WordProg) : WordProg :=
  .letIn (.call1 sProg (.var 0))
    (.letIn
      (.binOp .dropW
        (.binOp .takeW (.unOp .sndOp (.unOp .fstOp (.var 2)))
          (.binOp .subN (.unOp .pow2Nat (.binOp .addN (.var 1) (.cNat 1))) (.cNat 1)))
        (.binOp .subN (.unOp .pow2Nat (.var 1)) (.cNat 1)))
      (.letIn
        (.call1 sliceMatchCountProg (.mkPair (.mkPair (.var 2) (.var 1)) (.var 0)))
        (.letIn
          (.call1 circuitCodeBoundProg (.mkPair (.var 3) (.var 2)))
          bcStepLargeTailProg)))

/-- Closed 1-arg `WordProg` computing one Borel–Cantelli rational accumulation step `bcRatStep`. -/
def bcStepProg (sProg : WordProg) : WordProg :=
  .letIn (.unOp .fstOp (.unOp .fstOp (.var 0)))
    (.ifThenElse (.binOp .ltN (.var 0) (.cNat 5))
      bcStepSmallProg
      (bcStepLargeProg sProg))

private def bcMartingaleTailProg : WordProg :=
  .letIn (.unOp .pow2Nat (.binOp .addN (.var 1) (.cNat 1)))
    (.mkPair
      (.binOp .addN
        (.binOp .mulN (.unOp .fstOp (.var 1)) (.var 0))
        (.unOp .sndOp (.var 1)))
      (.binOp .mulN (.unOp .sndOp (.var 1)) (.var 0)))

/-- Closed 1-arg `WordProg` parameterized by a size-function program `sProg` computing the exact
rational value of `bcMartingale s w` on input `[.word w]`. -/
def bcMartingaleProg (sProg : WordProg) : WordProg :=
  .letIn (.unOp .log2Nat (.binOp .addN (.unOp .wordLen (.var 0)) (.cNat 1)))
    (.letIn
      (.forLoop (.binOp .addN (.var 0) (.cNat 1)) (.mkPair (.cNat 0) (.cNat 1))
        (.call1 (bcStepProg sProg) (.mkPair (.mkPair (.var 1) (.var 3)) (.var 0))))
      bcMartingaleTailProg)

private theorem bcStepSmallProg_evalBound (k num den B : Nat) (w : Prefix)
    (hk5 : k < 5) (hnum : Nat.size num ≤ B) (hden : Nat.size den ≤ B)
    (hw : w.length ≤ B) (hB : 30 ≤ B) :
    let arg := Val.pair (.pair (.nat k) (.word w)) (.pair (.nat num) (.nat den))
    EvalBound bcStepSmallProg [.nat k, arg]
      (.pair (.nat (num * 2 ^ (k + 1) + den)) (.nat (den * 2 ^ (k + 1))))
      (45 * B) (45 * B) := by
  intro arg
  have h1 : Nat.size 1 = 1 := by decide
  have hk_sz : Nat.size k ≤ 3 := le_trans (Nat.size_le_size (by omega : k ≤ 4)) (by decide)
  have hk1_sz : Nat.size (k + 1) ≤ 3 := le_trans (Nat.size_le_size (by omega : k + 1 ≤ 5)) (by decide)
  have hpow_sz : Nat.size (2 ^ (k + 1)) = k + 2 := nat_size_pow2 (k + 1)
  have hntd_sz : Nat.size (num * 2 ^ (k + 1)) ≤ B + 8 := by
    have := nat_size_mul_le num (2 ^ (k + 1)); omega
  have hdtd_sz : Nat.size (den * 2 ^ (k + 1)) ≤ B + 8 := by
    have := nat_size_mul_le den (2 ^ (k + 1)); omega
  have hsum_sz : Nat.size (num * 2 ^ (k + 1) + den) ≤ B + 10 := by
    have := nat_size_add_le (num * 2 ^ (k + 1)) den; omega
  have harg_sz : valSize arg ≤ 4 * B := by
    have : valSize arg = Nat.size k + 1 + (w.length + 1) + 1 +
        (Nat.size num + 1 + (Nat.size den + 1) + 1) + 1 := rfl
    linarith
  let e1 : List Val := [.nat k, arg]
  have he1_sz : envSize e1 ≤ 5 * B := by
    have : envSize e1 = Nat.size k + 1 + (valSize arg + 0) := rfl
    linarith
  have hk1 := ebAdd (ebVar 0 e1 (.nat k)) (evalBound_cNat 1 e1) (S := 8 * B)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
    (by dsimp only [valSize]; linarith)
  have htd := evalBound_weaken
    (ebPow2 hk1 (S := 45 * B) (by linarith) (by dsimp only [valSize]; linarith))
    (T' := 2 * B) (S' := 45 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let e2 : List Val := .nat (2 ^ (k + 1)) :: e1
  have he2_sz : envSize e2 ≤ 6 * B := by
    have : envSize e2 = Nat.size (2 ^ (k + 1)) + 1 + envSize e1 := by simp [e2, envSize, valSize]
    linarith
  have hsd := ebSnd (ebVar 2 e2 arg) (S := 10 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hnum_e := ebFst hsd (S := 10 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hden_e := ebSnd hsd (S := 10 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hmul1 := evalBound_weaken
    (ebMul hnum_e (ebVar 0 e2 (.nat (2 ^ (k + 1)))) (S := 12 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 10 * B) (S' := 12 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hadd := evalBound_weaken
    (ebAdd hmul1 hden_e (S := 16 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 20 * B) (S' := 16 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hmul2 := evalBound_weaken
    (ebMul hden_e (ebVar 0 e2 (.nat (2 ^ (k + 1)))) (S := 16 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 10 * B) (S' := 16 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hpair := ebPairS hadd hmul2 (S := 45 * B) (by linarith)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  exact evalBound_weaken (ebLetS htd hpair) (by dsimp only [valSize]; linarith) (Nat.le_refl _)

private theorem bcStepLargeTailProg_evalBound (k sk num den M cnt B : Nat) (w u : Prefix)
    (hnum : Nat.size num ≤ B) (hden : Nat.size den ≤ B)
    (hw : w.length ≤ B) (hk : k ≤ B) (hsk : sk ≤ B) (hu_lew : u.length ≤ w.length)
    (hMsz : Nat.size M ≤ B) (hcnt_sz : Nat.size cnt ≤ B) (hB : 30 ≤ B) :
    let arg := Val.pair (.pair (.nat k) (.word w)) (.pair (.nat num) (.nat den))
    let e5 : List Val := [.nat M, .nat cnt, .word u, .nat sk, .nat k, arg]
    let tn := 2 ^ u.length * cnt
    let td := 2 ^ (k + 1) * M
    EvalBound bcStepLargeTailProg e5
      (.pair (.nat (num * td + tn * den)) (.nat (den * td))) (85 * B) (2000 * B) := by
  intro arg e5 tn td
  have h1 : Nat.size 1 = 1 := by decide
  have hk_sz : Nat.size k ≤ k := nat_size_le_self k
  have hk1_sz : Nat.size (k + 1) ≤ k + 1 := nat_size_le_self (k + 1)
  have hsk_sz : Nat.size sk ≤ sk := nat_size_le_self sk
  have hu_sz : Nat.size u.length ≤ u.length := nat_size_le_self u.length
  have hpowu_sz : Nat.size (2 ^ u.length) = u.length + 1 := nat_size_pow2 u.length
  have hpowk1_sz : Nat.size (2 ^ (k + 1)) = k + 2 := nat_size_pow2 (k + 1)
  have htn_sz : Nat.size tn ≤ 2 * B + 1 := by
    have := nat_size_mul_le (2 ^ u.length) cnt; dsimp only [tn]; omega
  have htd_sz : Nat.size td ≤ 2 * B + 2 := by
    have := nat_size_mul_le (2 ^ (k + 1)) M; dsimp only [td]; omega
  have hntd_sz : Nat.size (num * td) ≤ 3 * B + 2 := by have := nat_size_mul_le num td; omega
  have htnd_sz : Nat.size (tn * den) ≤ 3 * B + 1 := by have := nat_size_mul_le tn den; omega
  have hdtd_sz : Nat.size (den * td) ≤ 3 * B + 2 := by have := nat_size_mul_le den td; omega
  have hsum_sz : Nat.size (num * td + tn * den) ≤ 3 * B + 4 := by
    have := nat_size_add_le (num * td) (tn * den); omega
  have harg_sz : valSize arg ≤ 5 * B := by
    have : valSize arg = Nat.size k + 1 + (w.length + 1) + 1 +
        (Nat.size num + 1 + (Nat.size den + 1) + 1) + 1 := rfl
    linarith
  have he5_sz : envSize e5 ≤ 15 * B := by
    have : envSize e5 = Nat.size M + 1 + (Nat.size cnt + 1 + (u.length + 1 +
        (Nat.size sk + 1 + (Nat.size k + 1 + (valSize arg + 0))))) := rfl
    linarith
  have hlen_u := ebWordLen (ebVar 2 e5 (.word u)) (S := 20 * B)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hpowu := ebPow2 hlen_u (S := 24 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have htn_eb : EvalBound (.binOp .mulN (.unOp .pow2Nat (.unOp .wordLen (.var 2))) (.var 1)) e5
      (.nat tn) (10 * B) (2000 * B) :=
    evalBound_weaken
      (ebMul hpowu (ebVar 1 e5 (.nat cnt)) (S := 2000 * B) (by linarith)
        (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
      (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let e6 : List Val := .nat tn :: e5
  have he6_sz : envSize e6 ≤ 18 * B := by
    have : envSize e6 = Nat.size tn + 1 + envSize e5 := by simp [e6, envSize, valSize]
    linarith
  have hk1_e6 := ebAdd (ebVar 5 e6 (.nat k)) (evalBound_cNat 1 e6) (S := 24 * B)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
    (by dsimp only [valSize]; linarith)
  have hpowk1 := ebPow2 hk1_e6 (S := 30 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have htd_eb : EvalBound (.binOp .mulN (.unOp .pow2Nat (.binOp .addN (.var 5) (.cNat 1))) (.var 1)) e6
      (.nat td) (10 * B) (2000 * B) :=
    evalBound_weaken
      (ebMul hpowk1 (ebVar 1 e6 (.nat M)) (S := 2000 * B) (by linarith)
        (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
      (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let e7 : List Val := .nat td :: e6
  have he7_sz : envSize e7 ≤ 21 * B := by
    have : envSize e7 = Nat.size td + 1 + envSize e6 := by simp [e7, envSize, valSize]
    linarith
  have hsd := ebSnd (ebVar 7 e7 arg) (S := 30 * B) (by linarith)
    (by dsimp only [valSize]; linarith)
  have hnum_e := ebFst hsd (S := 30 * B) (by linarith)
    (by dsimp only [valSize]; linarith)
  have hden_e := ebSnd hsd (S := 30 * B) (by linarith)
    (by dsimp only [valSize]; linarith)
  have hntd := evalBound_weaken
    (ebMul hnum_e (ebVar 0 e7 (.nat td)) (S := 60 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 16 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have htnd := evalBound_weaken
    (ebMul (ebVar 1 e7 (.nat tn)) hden_e (S := 60 * B) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 16 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hnew_num := evalBound_weaken
    (ebAdd hntd htnd (S := 100 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 36 * B) (S' := 100 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hnew_den := evalBound_weaken
    (ebMul hden_e (ebVar 0 e7 (.nat td)) (S := 60 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 16 * B) (S' := 60 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hpair := evalBound_weaken
    (ebPairS hnew_num hnew_den (S := 2000 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 60 * B) (S' := 2000 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  exact evalBound_weaken (ebLetS htn_eb (ebLetS htd_eb hpair)) (by linarith) (Nat.le_refl _)

private theorem bcStepLargeProg_evalBound (sProg : WordProg) (s : Nat → Nat)
    (k num den B Ts Ss : Nat) (w : Prefix) (_hk5 : 5 ≤ k)
    (hs : EvalBound sProg [.nat k] (.nat (s k)) Ts Ss)
    (hnum : Nat.size num ≤ B) (hden : Nat.size den ≤ B)
    (hw : w.length ≤ B) (hk : k ≤ B) (hsk : s k ≤ B)
    (hMsz : Nat.size (circuitCodeBound k (s k)) ≤ B) (hSs : Ss ≤ B) (hB : 30 ≤ B) :
    let arg := Val.pair (.pair (.nat k) (.word w)) (.pair (.nat num) (.nat den))
    let M := circuitCodeBound k (s k)
    let u := slicePrefix k w
    let tn := 2 ^ u.length * sliceMatchCount k (s k) u
    let td := 2 ^ (k + 1) * M
    EvalBound (bcStepLargeProg sProg) [.nat k, arg]
      (.pair (.nat (num * td + tn * den)) (.nat (den * td)))
      (Ts + (M + 2) * ((w.length + 1) * ((s k + 2) * (3000 * B))) + 100 * B) (2000 * B) := by
  intro arg M u tn td
  have h1 : Nat.size 1 = 1 := by decide
  have hk_sz : Nat.size k ≤ k := nat_size_le_self k
  have hk1_sz : Nat.size (k + 1) ≤ k + 1 := nat_size_le_self (k + 1)
  have hsk_sz : Nat.size (s k) ≤ s k := nat_size_le_self (s k)
  have hu_le2k : u.length ≤ 2 ^ k := slicePrefix_length_le k w
  have hu_lew : u.length ≤ w.length := by
    unfold u slicePrefix
    have : (w.take (sliceEnd k)).length ≤ w.length := by simp [List.length_take]
    rw [List.length_drop]; omega
  have hMsz' : Nat.size M ≤ B := hMsz
  have hcnt_le : sliceMatchCount k (s k) u ≤ M := sliceMatchCount_le_bound k (s k) u
  have hcnt_sz : Nat.size (sliceMatchCount k (s k) u) ≤ B := le_trans (Nat.size_le_size hcnt_le) hMsz'
  have hpowk_sz : Nat.size (2 ^ k) = k + 1 := nat_size_pow2 k
  have hpowk1_sz : Nat.size (2 ^ (k + 1)) = k + 2 := nat_size_pow2 (k + 1)
  have hst_sz : Nat.size (2 ^ k - 1) ≤ k + 1 :=
    le_trans (Nat.size_le_size (Nat.sub_le _ _)) (by omega)
  have hend_sz : Nat.size (2 ^ (k + 1) - 1) ≤ k + 2 :=
    le_trans (Nat.size_le_size (Nat.sub_le _ _)) (by omega)
  have harg_sz : valSize arg ≤ 5 * B := by
    have : valSize arg = Nat.size k + 1 + (w.length + 1) + 1 +
        (Nat.size num + 1 + (Nat.size den + 1) + 1) + 1 := rfl
    linarith
  let e1 : List Val := [.nat k, arg]
  have he1_sz : envSize e1 ≤ 7 * B := by
    have : envSize e1 = Nat.size k + 1 + (valSize arg + 0) := rfl; linarith
  have hsk_eb : EvalBound (.call1 sProg (.var 0)) e1 (.nat (s k)) (Ts + 2 * B) (2000 * B) :=
    evalBound_weaken
      (ebCallS (ebVar 0 e1 (.nat k)) hs (S := 2000 * B) (by dsimp only [valSize]; linarith) (by linarith))
      (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let e2 : List Val := .nat (s k) :: e1
  have he2_sz : envSize e2 ≤ 9 * B := by
    have : envSize e2 = Nat.size (s k) + 1 + envSize e1 := by simp [e2, envSize, valSize]
    linarith
  have hw_v := ebSnd (ebFst (ebVar 2 e2 arg) (S := 18 * B) (by linarith) (by dsimp only [valSize]; linarith))
    (S := 18 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hk1_v := ebAdd (ebVar 1 e2 (.nat k)) (evalBound_cNat 1 e2) (S := 16 * B)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
    (by dsimp only [valSize]; linarith)
  have hend_v := ebSub (ebPow2 hk1_v (S := 18 * B) (by linarith) (by dsimp only [valSize]; linarith))
    (evalBound_cNat 1 e2) (S := 20 * B) (by linarith)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have htake_len : (w.take (2 ^ (k + 1) - 1)).length ≤ w.length := by simp
  have htake_se : (w.take (sliceEnd k)).length ≤ w.length := by simp
  have hdrop_se : ((w.take (sliceEnd k)).drop (sliceStart k)).length ≤ w.length := hu_lew
  have htake_v := ebTakeW hw_v hend_v (S := 30 * B) (by linarith)
    (by dsimp only [valSize]; linarith)
    (by dsimp only [valSize]; linarith)
  have hst_v := ebSub
    (ebPow2 (ebVar 1 e2 (.nat k)) (S := 16 * B) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith))
    (evalBound_cNat 1 e2) (S := 20 * B) (by linarith)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hu_eb : EvalBound
      (.binOp .dropW
        (.binOp .takeW (.unOp .sndOp (.unOp .fstOp (.var 2)))
          (.binOp .subN (.unOp .pow2Nat (.binOp .addN (.var 1) (.cNat 1))) (.cNat 1)))
        (.binOp .subN (.unOp .pow2Nat (.var 1)) (.cNat 1)))
      e2 (.word u) (26 * B) (2000 * B) :=
    evalBound_weaken
      (ebDropW htake_v hst_v (S := 2000 * B) (by linarith)
        (by dsimp only [valSize]; linarith)
        (by dsimp only [valSize]; linarith))
      (by dsimp only [valSize]; linarith)
      (Nat.le_refl _)
  let e3 : List Val := .word u :: e2
  have he3_sz : envSize e3 ≤ 11 * B := by
    have : envSize e3 = u.length + 1 + envSize e2 := by simp [e3, envSize, valSize]
    linarith
  have hks_p := ebPairS (ebVar 2 e3 (.nat k)) (ebVar 1 e3 (.nat (s k))) (S := 20 * B)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
    (by dsimp only [valSize]; linarith)
  have hmc_arg := evalBound_weaken
    (ebPairS hks_p (ebVar 0 e3 (.word u)) (S := 24 * B) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 10 * B) (S' := 24 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hBmc : Nat.size M + k + s k + u.length + 30 ≤ 5 * B := by linarith
  have h360_le : 360 * (Nat.size M + k + s k + u.length + 30) ≤ 1800 * B := by linarith
  have hTmc : (M + 2) * ((u.length + 1) * ((s k + 2) * (360 * (Nat.size M + k + s k + u.length + 30)))) ≤
      (M + 2) * ((w.length + 1) * ((s k + 2) * (1800 * B))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ h360_le))
  have hcnt_eb : EvalBound
      (.call1 sliceMatchCountProg (.mkPair (.mkPair (.var 2) (.var 1)) (.var 0))) e3
      (.nat (sliceMatchCount k (s k) u))
      (10 * B + (M + 2) * ((w.length + 1) * ((s k + 2) * (1800 * B))) + 1) (2000 * B) :=
    evalBound_weaken
      (ebCallS hmc_arg (sliceMatchCountProg_evalBound k (s k) u hu_le2k) (S := 2000 * B)
        (by linarith) (by linarith))
      (by linarith) (Nat.le_refl _)
  let e4 : List Val := .nat (sliceMatchCount k (s k) u) :: e3
  have he4_sz : envSize e4 ≤ 13 * B := by
    have : envSize e4 = Nat.size (sliceMatchCount k (s k) u) + 1 + envSize e3 := by
      simp [e4, envSize, valSize]
    linarith
  have hcb_arg := evalBound_weaken
    (ebPairS (ebVar 3 e4 (.nat k)) (ebVar 2 e4 (.nat (s k))) (S := 24 * B)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith))
    (T' := 6 * B) (S' := 24 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hcb_B : s k * (2 * Nat.size (k + s k) + 6) + Nat.size k + Nat.size (s k) + 20 ≤
      8 * (Nat.size M + k + s k + 10) + Nat.size k + Nat.size (s k) + 20 := by
    by_cases hs0 : s k = 0
    · simp [hs0]
    · have hns1 : 1 ≤ k + s k := by omega
      have h16 : 16 * (k + s k) * (k + s k) ≥ 2 ^ (2 * Nat.size (k + s k) + 2) := by
        have hlb : 2 ^ (Nat.size (k + s k) - 1) ≤ k + s k := two_pow_size_sub_one_le hns1
        calc 2 ^ (2 * Nat.size (k + s k) + 2)
            = 16 * (2 ^ (Nat.size (k + s k) - 1) * 2 ^ (Nat.size (k + s k) - 1)) := by
                have hsp : 1 ≤ Nat.size (k + s k) := Nat.size_pos.mpr hns1
                have heq : 2 * Nat.size (k + s k) + 2 =
                    4 + (Nat.size (k + s k) - 1) + (Nat.size (k + s k) - 1) := by omega
                rw [heq, Nat.pow_add, Nat.pow_add]; norm_num; ring
          _ ≤ 16 * ((k + s k) * (k + s k)) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul hlb hlb)
          _ = 16 * (k + s k) * (k + s k) := by ring
      have hM_ge : 2 ^ (s k * (2 * Nat.size (k + s k) + 2)) ≤ M := by
        dsimp only [M, circuitCodeBound, gateRadix]
        calc 2 ^ (s k * (2 * Nat.size (k + s k) + 2))
            = (2 ^ (2 * Nat.size (k + s k) + 2)) ^ s k := by rw [← Nat.pow_mul, Nat.mul_comm]
          _ ≤ (16 * (k + s k) * (k + s k)) ^ s k := Nat.pow_le_pow_left h16 (s k)
          _ ≤ (2 + 2 * (k + s k)) * (16 * (k + s k) * (k + s k)) ^ s k :=
              Nat.le_mul_of_pos_left _ (by omega)
      have hM_lt : M < 2 ^ Nat.size M := Nat.lt_size_self M
      have hexp : s k * (2 * Nat.size (k + s k) + 2) < Nat.size M :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hM_ge hM_lt)
      have hsplit : s k * (2 * Nat.size (k + s k) + 6) =
          s k * (2 * Nat.size (k + s k) + 2) + 4 * s k := by ring
      linarith
  have hcb_32 : 32 * (s k * (2 * Nat.size (k + s k) + 6) + Nat.size k + Nat.size (s k) + 20) ≤
      1000 * B := by linarith
  have hcb_eb : EvalBound (.call1 circuitCodeBoundProg (.mkPair (.var 3) (.var 2))) e4 (.nat M)
      (6 * B + (s k + 2) * (1000 * B) + 1) (2000 * B) :=
    evalBound_weaken
      (ebCallS hcb_arg (circuitCodeBoundProg_evalBound k (s k)) (S := 2000 * B) (by linarith) (by linarith))
      (by have := Nat.mul_le_mul_left (s k + 2) hcb_32; linarith) (Nat.le_refl _)
  have htail_eb := bcStepLargeTailProg_evalBound k (s k) num den M (sliceMatchCount k (s k) u) B w u
    hnum hden hw hk hsk hu_lew hMsz' hcnt_sz hB
  have hfull := ebLetS hsk_eb (ebLetS hu_eb (ebLetS hcnt_eb (ebLetS hcb_eb htail_eb)))
  refine evalBound_weaken hfull ?_ (Nat.le_refl _)
  have h1000 : (s k + 2) * (1000 * B) ≤ (M + 2) * ((w.length + 1) * ((s k + 2) * (1000 * B))) :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < w.length + 1))
      (Nat.le_mul_of_pos_left _ (by omega : 0 < M + 2))
  have h200_ge : 800 * B ≤ (M + 2) * ((w.length + 1) * ((s k + 2) * (200 * B))) := by
    have h1 : 2 * (200 * B) ≤ (s k + 2) * (200 * B) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (s k + 2) * (200 * B) ≤ (w.length + 1) * ((s k + 2) * (200 * B)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h3 : 2 * ((w.length + 1) * ((s k + 2) * (200 * B))) ≤
        (M + 2) * ((w.length + 1) * ((s k + 2) * (200 * B))) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  have hsplit : (M + 2) * ((w.length + 1) * ((s k + 2) * (3000 * B))) =
      (M + 2) * ((w.length + 1) * ((s k + 2) * (1800 * B))) +
      (M + 2) * ((w.length + 1) * ((s k + 2) * (1000 * B))) +
      (M + 2) * ((w.length + 1) * ((s k + 2) * (200 * B))) := by ring
  linarith

private theorem bcStepProg_evalBound (sProg : WordProg) (s : Nat → Nat)
    (k num den B Ts Ss : Nat) (w : Prefix)
    (hs : EvalBound sProg [.nat k] (.nat (s k)) Ts Ss)
    (hnum : Nat.size num ≤ B) (hden : Nat.size den ≤ B)
    (hw : w.length ≤ B) (hk : k ≤ B) (hsk : s k ≤ B)
    (hMsz : Nat.size (circuitCodeBound k (s k)) ≤ B) (hSs : Ss ≤ B) (hB : 30 ≤ B) :
    let arg := Val.pair (.pair (.nat k) (.word w)) (.pair (.nat num) (.nat den))
    let M := circuitCodeBound k (s k)
    let st := bcRatStep s k w (num, den)
    EvalBound (bcStepProg sProg) [arg] (.pair (.nat st.1) (.nat st.2))
      (Ts + (M + 2) * ((w.length + 1) * ((s k + 2) * (3000 * B))) + 200 * B) (2000 * B) := by
  intro arg M st
  have h5 : Nat.size 5 = 3 := by decide
  have hk_sz : Nat.size k ≤ k := nat_size_le_self k
  have harg_sz : valSize arg ≤ 5 * B := by
    have : valSize arg = Nat.size k + 1 + (w.length + 1) + 1 +
        (Nat.size num + 1 + (Nat.size den + 1) + 1) + 1 := rfl
    linarith
  let e0 : List Val := [arg]
  have he0_sz : envSize e0 ≤ 5 * B := by
    have : envSize e0 = valSize arg := by simp [e0, envSize]
    linarith
  have hf1 := ebFst (ebVar 0 e0 arg) (S := 14 * B) (by linarith) (by dsimp only [valSize]; linarith)
  have hk_eb := evalBound_weaken
    (ebFst hf1 (S := 2000 * B) (by linarith) (by dsimp only [valSize]; linarith))
    (T' := 12 * B) (S' := 2000 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let e1 : List Val := [.nat k, arg]
  have he1_sz : envSize e1 ≤ 7 * B := by
    have : envSize e1 = Nat.size k + 1 + envSize e0 := by simp [e1, e0, envSize, valSize]
    linarith
  have hcond := evalBound_weaken
    (ebLtN (ebVar 0 e1 (.nat k)) (evalBound_cNat 5 e1) (S := 2000 * B)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith) (by linarith))
    (T' := 4 * B) (S' := 2000 * B) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  by_cases hk5 : k < 5
  · have hbr := evalBound_weaken (bcStepSmallProg_evalBound k num den B w hk5 hnum hden hw hB)
      (Nat.le_refl _) (by linarith : 45 * B ≤ 2000 * B)
    have hif := ebIfTrueS (e := bcStepLargeProg sProg) (S := 2000 * B) hcond
      (by simp [Val.asBool, hk5]) hbr
    have hfull := ebLetS hk_eb hif
    have hst_eq : st = (num * 2 ^ (k + 1) + den, den * 2 ^ (k + 1)) := by
      simp [st, bcRatStep, hk5]
    rw [hst_eq]
    exact evalBound_weaken hfull (by omega) (Nat.le_refl _)
  · have hbr := bcStepLargeProg_evalBound sProg s k num den B Ts Ss w (by omega) hs hnum hden hw hk hsk hMsz hSs hB
    have hif := ebIfFalseS (t := bcStepSmallProg) (S := 2000 * B) hcond
      (by simp [Val.asBool, hk5]) hbr
    have hfull := ebLetS hk_eb hif
    have hst_eq : st =
        (num * (2 ^ (k + 1) * M) + (2 ^ (slicePrefix k w).length * sliceMatchCount k (s k) (slicePrefix k w)) * den,
         den * (2 ^ (k + 1) * M)) := by
      simp [st, bcRatStep, hk5, M]
    rw [hst_eq]
    exact evalBound_weaken hfull (by linarith) (Nat.le_refl _)

private theorem bcMartingaleTailProg_evalBound (K acc1 acc2 A : Nat) (w : Prefix)
    (hK_le_w : K ≤ w.length) (hw_le_A : w.length + 30 ≤ A)
    (hnum_sz : Nat.size acc1 ≤ A) (hden_sz : Nat.size acc2 ≤ A) :
    EvalBound bcMartingaleTailProg [.pair (.nat acc1) (.nat acc2), .nat K, .word w]
      (.pair (.nat (acc1 * 2 ^ (K + 1) + acc2)) (.nat (acc2 * 2 ^ (K + 1))))
      (65 * A) (2100 * A) := by
  have h1 : Nat.size 1 = 1 := by decide
  have hK_sz : Nat.size K ≤ w.length := le_trans (nat_size_le_self K) hK_le_w
  have hK1_sz : Nat.size (K + 1) ≤ K + 1 := nat_size_le_self (K + 1)
  have hpowK1_sz : Nat.size (2 ^ (K + 1)) = K + 2 := nat_size_pow2 (K + 1)
  let e2 : List Val := [.pair (.nat acc1) (.nat acc2), .nat K, .word w]
  have he2_sz : envSize e2 ≤ 5 * A := by
    have : envSize e2 = Nat.size acc1 + 1 + (Nat.size acc2 + 1) + 1 +
        (Nat.size K + 1 + (w.length + 1 + 0)) := rfl
    linarith
  have htden_eb : EvalBound (.unOp .pow2Nat (.binOp .addN (.var 1) (.cNat 1))) e2
      (.nat (2 ^ (K + 1))) (10 * A) (2100 * A) :=
    evalBound_weaken
      (ebPow2 (ebAdd (ebVar 1 e2 (.nat K)) (evalBound_cNat 1 e2) (S := 12 * A)
        (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
        (by dsimp only [valSize]; linarith))
        (S := 2100 * A) (by linarith) (by dsimp only [valSize]; linarith))
      (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let e3 : List Val := .nat (2 ^ (K + 1)) :: e2
  have he3_sz : envSize e3 ≤ 7 * A := by
    have : envSize e3 = Nat.size (2 ^ (K + 1)) + 1 + envSize e2 := by simp [e3, envSize, valSize]
    linarith
  have hfin_num_sz : Nat.size (acc1 * 2 ^ (K + 1) + acc2) ≤ 3 * A := by
    have hm := nat_size_mul_le acc1 (2 ^ (K + 1))
    have ha := nat_size_add_le (acc1 * 2 ^ (K + 1)) acc2
    omega
  have hfin_den_sz : Nat.size (acc2 * 2 ^ (K + 1)) ≤ 3 * A := by
    have hm := nat_size_mul_le acc2 (2 ^ (K + 1)); omega
  have ha1 := ebFst (ebVar 1 e3 (.pair (.nat acc1) (.nat acc2))) (S := 14 * A)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have ha2 := ebSnd (ebVar 1 e3 (.pair (.nat acc1) (.nat acc2))) (S := 14 * A)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hm1 := evalBound_weaken
    (ebMul ha1 (ebVar 0 e3 (.nat (2 ^ (K + 1)))) (S := 24 * A) (by linarith)
      (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; have := nat_size_mul_le acc1 (2 ^ (K + 1)); linarith))
    (T' := 12 * A) (S' := 24 * A)
    (by dsimp only [valSize]; have := nat_size_mul_le acc1 (2 ^ (K + 1)); linarith) (Nat.le_refl _)
  have hadd_f := evalBound_weaken
    (ebAdd hm1 ha2 (S := 40 * A) (by linarith)
      (by dsimp only [valSize]; have := nat_size_mul_le acc1 (2 ^ (K + 1)); linarith)
      (by dsimp only [valSize]; linarith))
    (T' := 24 * A) (S' := 40 * A) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hm2 := evalBound_weaken
    (ebMul ha2 (ebVar 0 e3 (.nat (2 ^ (K + 1)))) (S := 40 * A) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 12 * A) (S' := 40 * A) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hpair_f := evalBound_weaken
    (ebPairS hadd_f hm2 (S := 2100 * A) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 50 * A) (S' := 2100 * A) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  exact evalBound_weaken (ebLetS htden_eb hpair_f) (by linarith) (Nat.le_refl _)

private theorem bcMartingaleLoop_evalBound (sProg : WordProg) (s : Nat → Nat)
    (w : Prefix) (B Tmax Mmax Smax : Nat)
    (hspec : ∀ k ≤ sliceOf w.length,
      ∃ Ts Ss, EvalBound sProg [.nat k] (.nat (s k)) Ts Ss ∧
        Ts ≤ Tmax ∧ Ss ≤ B ∧ s k ≤ Smax ∧ Smax ≤ B ∧
        circuitCodeBound k (s k) ≤ Mmax ∧
        k + 2 + Nat.size (circuitCodeBound k (s k)) ≤ B)
    (hacc_bound : (sliceOf w.length + 1) * B + sliceOf w.length + w.length + 40 ≤ B * (sliceOf w.length + 2))
    (_hw_le : w.length + 30 ≤ B) :
    let K := sliceOf w.length
    let A := B * (K + 2)
    let Tstep := Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 180 * A
    EvalBound
      (.forLoop (.binOp .addN (.var 0) (.cNat 1)) (.mkPair (.cNat 0) (.cNat 1))
        (.call1 (bcStepProg sProg) (.mkPair (.mkPair (.var 1) (.var 3)) (.var 0))))
      [.nat K, .word w]
      (.pair (.nat (bcRatAcc s w (K + 1)).1) (.nat (bcRatAcc s w (K + 1)).2))
      (6 * A + 6 * A + 1 + (K + 1) * Tstep) (2100 * A) := by
  intro K A Tstep
  have h1 : Nat.size 1 = 1 := by decide
  have h0 : Nat.size 0 = 0 := by decide
  have hA_ge_B : B ≤ A := Nat.le_mul_of_pos_right B (by omega)
  have hacc_A : (K + 1) * B + K + w.length + 40 ≤ A := hacc_bound
  have hA30 : 30 ≤ A := by linarith
  have hK_le_w : K ≤ w.length := by
    unfold K sliceOf
    exact Nat.le_of_lt_succ (Nat.log_lt_self 2 (by omega : w.length + 1 ≠ 0))
  have hK_sz : Nat.size K ≤ w.length := le_trans (nat_size_le_self K) hK_le_w
  have hK1_sz : Nat.size (K + 1) ≤ K + 1 := nat_size_le_self (K + 1)
  let e1 : List Val := [.nat K, .word w]
  have he1_sz : envSize e1 ≤ 2 * A := by
    have : envSize e1 = Nat.size K + 1 + (w.length + 1 + 0) := rfl
    linarith
  have hbound := evalBound_weaken
    (ebAdd (ebVar 0 e1 (.nat K)) (evalBound_cNat 1 e1) (S := 10 * A)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith))
    (T' := 6 * A) (S' := 10 * A) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hinit := evalBound_weaken
    (ebPairS (evalBound_cNat 0 e1) (evalBound_cNat 1 e1) (S := 10 * A)
      (by linarith) (by dsimp only [valSize]; linarith)
      (by dsimp only [valSize]; linarith))
    (T' := 6 * A) (S' := 10 * A) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  let Inv : Nat → Val → Prop := fun m acc =>
    acc = .pair (.nat (bcRatAcc s w m).1) (.nat (bcRatAcc s w m).2)
  have hD_all : ∀ k < K + 1, k + 2 + Nat.size (circuitCodeBound k (s k)) ≤ B := by
    intro k hk
    obtain ⟨_, _, _, _, _, _, _, _, hB⟩ := hspec k (by omega)
    exact hB
  have hloop := ebForLoopS (T_step := Tstep) (S_step := 2100 * A) Inv hbound hinit rfl
    (by linarith) (by linarith)
    (fun k acc hlt hacc => by
      dsimp only [Inv] at hacc
      subst hacc
      have hk_leK : k ≤ K := by omega
      obtain ⟨Ts, Ss, hs_eb, hTs, hSs, hsk_S, hS_B, hM_le, hM_B⟩ := hspec k hk_leK
      have hden_sz : Nat.size (bcRatAcc s w k).2 ≤ k * B + 1 :=
        bcRatAcc_den_size_le s w B k (fun j hj => hD_all j (by omega))
      have hnum_sz : Nat.size (bcRatAcc s w k).1 ≤ A := by
        have h1 := bcRatAcc_num_le s w k
        have h2 : Nat.size (bcRatAcc s w k).1 ≤ Nat.size (k * 2 ^ w.length * (bcRatAcc s w k).2) :=
          Nat.size_le_size h1
        have h3 := nat_size_mul_le (k * 2 ^ w.length) (bcRatAcc s w k).2
        have h4 := nat_size_mul_le k (2 ^ w.length)
        have h5 : Nat.size (2 ^ w.length) = w.length + 1 := nat_size_pow2 w.length
        have h6 : Nat.size k ≤ K := le_trans (nat_size_le_self k) hk_leK
        have hkB : k * B ≤ (K + 1) * B := Nat.mul_le_mul_right B (by omega)
        linarith
      have hden_A : Nat.size (bcRatAcc s w k).2 ≤ A := by
        have hkB : k * B ≤ (K + 1) * B := Nat.mul_le_mul_right B (by omega)
        linarith
      have hk_sz' : Nat.size k ≤ A := le_trans (nat_size_le_self k) (by linarith)
      let f0 : List Val := .pair (.nat (bcRatAcc s w k).1) (.nat (bcRatAcc s w k).2) :: .nat k :: e1
      have hf0_sz : envSize f0 ≤ 6 * A := by
        have : envSize f0 =
            Nat.size (bcRatAcc s w k).1 + 1 + (Nat.size (bcRatAcc s w k).2 + 1) + 1 +
            (Nat.size k + 1 + envSize e1) := by simp [f0, envSize, valSize]
        linarith
      have hkw := ebPairS (ebVar 1 f0 (.nat k)) (ebVar 3 f0 (.word w)) (S := 12 * A)
        (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
        (by dsimp only [valSize]; linarith)
      have harg := evalBound_weaken
        (ebPairS hkw (ebVar 0 f0 (.pair (.nat (bcRatAcc s w k).1) (.nat (bcRatAcc s w k).2)))
          (S := 20 * A) (by linarith) (by dsimp only [valSize]; linarith)
          (by dsimp only [valSize]; linarith))
        (T' := 12 * A) (S' := 20 * A) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
      have hstep_eb := bcStepProg_evalBound sProg s k (bcRatAcc s w k).1 (bcRatAcc s w k).2 A Ts Ss w
        hs_eb hnum_sz hden_A (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hA30
      have hcall := ebCallS harg hstep_eb (S := 2100 * A) (by linarith) (by linarith)
      refine ⟨_, _, hcall, rfl, ?_⟩
      have hM_mul : (circuitCodeBound k (s k) + 2) * ((w.length + 1) * ((s k + 2) * (3000 * A))) ≤
          (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3000 * A))) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.le_refl _)))
      have h100_ge : 400 * A ≤ (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (100 * A))) := by
        have h1 : 2 * (100 * A) ≤ (Smax + 2) * (100 * A) := Nat.mul_le_mul_right _ (by omega)
        have h2 : (Smax + 2) * (100 * A) ≤ (w.length + 1) * ((Smax + 2) * (100 * A)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have h3 : 2 * ((w.length + 1) * ((Smax + 2) * (100 * A))) ≤
            (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (100 * A))) :=
          Nat.mul_le_mul_right _ (by omega)
        linarith
      have hsplit : (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) =
          (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3000 * A))) +
          (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (100 * A))) := by ring
      dsimp only [Tstep, valSize]
      linarith)
  obtain ⟨vf, hvf, hloop_eb⟩ := hloop
  dsimp only [Inv] at hvf
  subst hvf
  exact hloop_eb

/-- Master `EvalBound` specification of `bcMartingaleProg sProg` on any prefix `w`, yielding exact
rational evaluation of `bcMartingale s w` along with explicit time and space bounds. -/
theorem bcMartingaleProg_evalBound (sProg : WordProg) (s : Nat → Nat)
    (w : Prefix) (B Tmax Mmax Smax : Nat)
    (hspec : ∀ k ≤ sliceOf w.length,
      ∃ Ts Ss, EvalBound sProg [.nat k] (.nat (s k)) Ts Ss ∧
        Ts ≤ Tmax ∧ Ss ≤ B ∧ s k ≤ Smax ∧ Smax ≤ B ∧
        circuitCodeBound k (s k) ≤ Mmax ∧
        k + 2 + Nat.size (circuitCodeBound k (s k)) ≤ B)
    (hacc_bound : (sliceOf w.length + 1) * B + sliceOf w.length + w.length + 40 ≤ B * (sliceOf w.length + 2))
    (hw_le : w.length + 30 ≤ B) :
    let K := sliceOf w.length
    let A := B * (K + 2)
    ∃ num den : Nat, 0 < den ∧
      bcMartingale s w = (num : ℚ) / (den : ℚ) ∧
      EvalBound (bcMartingaleProg sProg) [.word w] (.pair (.nat num) (.nat den))
        ((K + 2) * (Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 200 * A))
        (2100 * A) := by
  intro K A
  have h1 : Nat.size 1 = 1 := by decide
  have hA_ge_B : B ≤ A := Nat.le_mul_of_pos_right B (by omega)
  have hacc_A : (K + 1) * B + K + w.length + 40 ≤ A := hacc_bound
  have hK_le_w : K ≤ w.length := by
    unfold K sliceOf
    exact Nat.le_of_lt_succ (Nat.log_lt_self 2 (by omega : w.length + 1 ≠ 0))
  have hlog_sz : Nat.size (Nat.log 2 (w.length + 1)) ≤ w.length :=
    le_trans (nat_size_le_self K) hK_le_w
  have hK1_sz : Nat.size (K + 1) ≤ K + 1 := nat_size_le_self (K + 1)
  have hw_sz : Nat.size w.length ≤ w.length := nat_size_le_self w.length
  have hw1_sz : Nat.size (w.length + 1) ≤ w.length + 1 := nat_size_le_self (w.length + 1)
  let e0 : List Val := [.word w]
  have he0_sz : envSize e0 ≤ A := by
    have : envSize e0 = w.length + 1 := by simp [e0, envSize, valSize]
    linarith
  have hwlen := ebWordLen (ebVar 0 e0 (.word w)) (S := 4 * A)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hw1 := ebAdd hwlen (evalBound_cNat 1 e0) (S := 8 * A) (by linarith)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hK_eb : EvalBound (.unOp .log2Nat (.binOp .addN (.unOp .wordLen (.var 0)) (.cNat 1)))
      e0 (.nat K) (10 * A) (2100 * A) :=
    evalBound_weaken
      (ebLog2 hw1 (S := 2100 * A) (by linarith) (by dsimp only [valSize]; linarith))
      (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hloop_eb := bcMartingaleLoop_evalBound sProg s w B Tmax Mmax Smax hspec hacc_bound hw_le
  set acc := bcRatAcc s w (K + 1)
  obtain ⟨hacc_den_pos, hacc_q⟩ := bcRatAcc_spec s w (K + 1)
  have hD_all : ∀ k < K + 1, k + 2 + Nat.size (circuitCodeBound k (s k)) ≤ B := by
    intro k hk; obtain ⟨_, _, _, _, _, _, _, _, hB⟩ := hspec k (by omega); exact hB
  have hden_sz : Nat.size acc.2 ≤ A := by
    have h1 : Nat.size acc.2 ≤ (K + 1) * B + 1 := bcRatAcc_den_size_le s w B (K + 1) hD_all
    linarith
  have hnum_sz : Nat.size acc.1 ≤ A := by
    have h1 := bcRatAcc_num_le s w (K + 1)
    have h2 : Nat.size acc.1 ≤ Nat.size ((K + 1) * 2 ^ w.length * acc.2) := Nat.size_le_size h1
    have h3 := nat_size_mul_le ((K + 1) * 2 ^ w.length) acc.2
    have h4 := nat_size_mul_le (K + 1) (2 ^ w.length)
    have h5 : Nat.size (2 ^ w.length) = w.length + 1 := nat_size_pow2 w.length
    have h6 : Nat.size acc.2 ≤ (K + 1) * B + 1 := bcRatAcc_den_size_le s w B (K + 1) hD_all
    linarith
  have htail_eb := bcMartingaleTailProg_evalBound K acc.1 acc.2 A w hK_le_w (by linarith) hnum_sz hden_sz
  have hfull := ebLetS hK_eb (ebLetS hloop_eb htail_eb)
  refine ⟨acc.1 * 2 ^ (K + 1) + acc.2, acc.2 * 2 ^ (K + 1),
    Nat.mul_pos hacc_den_pos Nat.one_le_two_pow, ?_, ?_⟩
  · unfold bcMartingale bcPartial
    rw [← hacc_q]
    have hq1 : (acc.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hacc_den_pos)
    have hq2 : ((2 : ℚ) ^ (K + 1)) ≠ 0 := by positivity
    rw [div_add_div _ _ hq1 hq2]
    push_cast
    ring
  · refine evalBound_weaken hfull ?_ (Nat.le_refl _)
    set Tstep : Nat := Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 180 * A
    change 10 * A + (6 * A + 6 * A + 1 + (K + 1) * Tstep + 65 * A + 1) + 1 ≤
        (K + 2) * (Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 200 * A)
    have hmul : (K + 2) * (Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 200 * A) =
        (Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 200 * A) +
        (K + 1) * (Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 200 * A) := by ring
    have hstep_le : (K + 1) * Tstep ≤
        (K + 1) * (Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 200 * A) :=
      Nat.mul_le_mul_left _ (by dsimp only [Tstep]; linarith)
    rw [hmul]
    have h87 : 10 * A + (6 * A + 6 * A + 1 + (K + 1) * Tstep + 65 * A + 1) + 1 ≤
        200 * A + (K + 1) * Tstep := by linarith
    omega

/-- Concrete 1-arg `WordProg` computing `n ↦ (p * 2 ^ n) / (q * n)`. -/
def quarterRatioProg (p q : Nat) : WordProg :=
  .binOp .divN (.binOp .mulN (.cNat p) (.unOp .pow2Nat (.var 0)))
    (.binOp .mulN (.cNat q) (.var 0))

/-- `EvalBound` specification of `quarterRatioProg p q`. -/
theorem quarterRatioProg_evalBound (p q n : Nat) :
    let S := 8 * (Nat.size p + Nat.size q + n + 10)
    EvalBound (quarterRatioProg p q) [.nat n] (.nat ((p * 2 ^ n) / (q * n))) (4 * S) S := by
  intro S
  let env : List Val := [.nat n]
  have hSdef : S = 8 * (Nat.size p + Nat.size q + n + 10) := rfl
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hpow_sz : Nat.size (2 ^ n) = n + 1 := nat_size_pow2 n
  have hnum_sz : Nat.size (p * 2 ^ n) ≤ Nat.size p + n + 1 := by
    have := nat_size_mul_le p (2 ^ n); omega
  have hden_sz : Nat.size (q * n) ≤ Nat.size q + n := by
    have := nat_size_mul_le q n; omega
  have hdiv_sz : Nat.size ((p * 2 ^ n) / (q * n)) ≤ Nat.size p + n + 1 :=
    le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hnum_sz
  have henv : envSize env = Nat.size n + 1 := by simp [env, envSize, valSize]
  have hp2 := ebPow2 (ebVar 0 env (.nat n)) (S := 3 * (Nat.size p + Nat.size q + n + 10))
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hnum := ebMul (evalBound_cNat p env) hp2 (S := 4 * (Nat.size p + Nat.size q + n + 10))
    (by linarith) (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hden := ebMul (evalBound_cNat q env) (ebVar 0 env (.nat n))
    (S := 4 * (Nat.size p + Nat.size q + n + 10))
    (by linarith) (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hdiv := ebDiv hnum hden (S := S) (by linarith)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  exact evalBound_weaken hdiv (by dsimp only [valSize]; linarith) (Nat.le_refl _)

private theorem bcMartingale_quarterRatio_eval {p q : Nat} (_hq : 0 < q) (hpq : 4 * p ≤ q)
    (w : Prefix) :
    ∃ num den : Nat, 0 < den ∧
      bcMartingale (fun n => (p * 2 ^ n) / (q * n)) w = (num : ℚ) / (den : ℚ) ∧
      progVal (bcMartingaleProg (quarterRatioProg p q)) [.word w] = .pair (.nat num) (.nat den) ∧
      progSpace (bcMartingaleProg (quarterRatioProg p q)) [.word w] ≤
        70000 * (Nat.size p + Nat.size q + 100) * (w.length + 1) ^ 2 := by
  let K := sliceOf w.length
  let B : Nat := 16 * (Nat.size p + Nat.size q + w.length + 100)
  have hK_le : K ≤ w.length :=
    Nat.le_of_lt_succ (Nat.log_lt_self 2 (by omega : w.length + 1 ≠ 0))
  have h2K_le : 2 ^ K ≤ w.length + 1 := Nat.pow_log_le_self 2 (by omega : w.length + 1 ≠ 0)
  let Mmax : Nat := 2 ^ (w.length + 15)
  let Smax : Nat := w.length + 1
  have hspec : ∀ k ≤ K, ∃ Ts Ss,
      EvalBound (quarterRatioProg p q) [.nat k] (.nat ((p * 2 ^ k) / (q * k))) Ts Ss ∧
      Ts ≤ 32 * (Nat.size p + Nat.size q + K + 10) ∧ Ss ≤ B ∧
      (p * 2 ^ k) / (q * k) ≤ Smax ∧ Smax ≤ B ∧
      circuitCodeBound k ((p * 2 ^ k) / (q * k)) ≤ Mmax ∧
      k + 2 + Nat.size (circuitCodeBound k ((p * 2 ^ k) / (q * k))) ≤ B := by
    intro k hk
    have hsk_le : (p * 2 ^ k) / (q * k) ≤ 2 ^ k / (4 * k) := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))]
        have hmul : (p * 2 ^ k) / (q * k) * (q * k) ≤ p * 2 ^ k := Nat.div_mul_le_self _ _
        have h4 : 4 * p * k ≤ q * k := Nat.mul_le_mul_right k hpq
        by_cases hp0 : p = 0
        · subst hp0; simp
        · have : (p * 2 ^ k) / (q * k) * (4 * p * k) ≤ p * 2 ^ k :=
            le_trans (Nat.mul_le_mul_left _ h4) hmul
          have hfactor : p * ((p * 2 ^ k) / (q * k) * (4 * k)) ≤ p * 2 ^ k := by linarith
          exact Nat.le_of_mul_le_mul_left hfactor (by omega)
    have h2k_le : 2 ^ k ≤ w.length + 1 := le_trans (Nat.pow_le_pow_right (by omega) hk) h2K_le
    have hsk_S : (p * 2 ^ k) / (q * k) ≤ Smax :=
      le_trans hsk_le (le_trans (Nat.div_le_self _ _) h2k_le)
    have hcb_le_pow : circuitCodeBound k ((p * 2 ^ k) / (q * k)) < 2 ^ (w.length + 15) := by
      by_cases hk5 : 5 ≤ k
      · have h1 := circuitCodeBound_le_two_pow_sub_quarter hk5 hsk_le
        have hexp : 2 ^ k - 2 ^ (k - 2) < w.length + 15 :=
          lt_of_le_of_lt (le_trans (Nat.sub_le _ _) h2k_le) (by omega)
        exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by omega) hexp)
      · have hsk0 : (p * 2 ^ k) / (q * k) ≤ 1 := by
          have : 2 ^ k / (4 * k) ≤ 1 := by interval_cases k <;> decide
          omega
        have hcb_small : circuitCodeBound k ((p * 2 ^ k) / (q * k)) ≤ 12 * (16 * 5 * 5) := by
          dsimp only [circuitCodeBound, gateRadix]
          have h1 : k + (p * 2 ^ k) / (q * k) ≤ 5 := by omega
          have h2 : (16 * (k + (p * 2 ^ k) / (q * k)) * (k + (p * 2 ^ k) / (q * k))) ^
              ((p * 2 ^ k) / (q * k)) ≤ (16 * 5 * 5) ^ 1 := by
            have hbase : 16 * (k + (p * 2 ^ k) / (q * k)) * (k + (p * 2 ^ k) / (q * k)) ≤ 16 * 5 * 5 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h1
            calc (16 * (k + (p * 2 ^ k) / (q * k)) * (k + (p * 2 ^ k) / (q * k))) ^ ((p * 2 ^ k) / (q * k))
                ≤ (16 * 5 * 5) ^ ((p * 2 ^ k) / (q * k)) := Nat.pow_le_pow_left hbase _
              _ ≤ (16 * 5 * 5) ^ 1 := Nat.pow_le_pow_right (by decide) hsk0
          rw [Nat.pow_one] at h2
          have h3 : 2 + 2 * (k + (p * 2 ^ k) / (q * k)) ≤ 12 := by omega
          exact Nat.mul_le_mul h3 h2
        have hlt : 12 * (16 * 5 * 5) < 2 ^ 15 := by decide
        exact lt_of_le_of_lt hcb_small (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    refine ⟨_, _, quarterRatioProg_evalBound p q k, ?_, ?_, hsk_S, ?_, Nat.le_of_lt hcb_le_pow, ?_⟩
    · omega
    · dsimp only [B]; omega
    · dsimp only [Smax, B]; omega
    · have hsz : Nat.size (circuitCodeBound k ((p * 2 ^ k) / (q * k))) ≤ w.length + 15 :=
        nat_size_le_of_lt_two_pow hcb_le_pow
      dsimp only [B]; omega
  obtain ⟨num, den, hden, hq_eq, heb⟩ := bcMartingaleProg_evalBound (quarterRatioProg p q)
    (fun n => (p * 2 ^ n) / (q * n)) w B (32 * (Nat.size p + Nat.size q + K + 10)) Mmax Smax
    hspec (by
      change (K + 1) * B + K + w.length + 40 ≤ B * (K + 2)
      have heq : B * (K + 2) = (K + 1) * B + B := by ring
      have hKw : K + w.length + 40 ≤ B := by dsimp only [B]; omega
      omega) (by dsimp only [B]; omega)
  refine ⟨num, den, hden, hq_eq, heb.1, le_trans heb.2.2 ?_⟩
  have hB_le : B ≤ 16 * (Nat.size p + Nat.size q + 100) * (w.length + 1) := by
    have hwl : w.length ≤ (Nat.size p + Nat.size q + 100) * w.length :=
      Nat.le_mul_of_pos_left w.length (by omega)
    have hsum : Nat.size p + Nat.size q + w.length + 100 ≤
        (Nat.size p + Nat.size q + 100) * (w.length + 1) := by
      have : (Nat.size p + Nat.size q + 100) * (w.length + 1) =
          (Nat.size p + Nat.size q + 100) * w.length + (Nat.size p + Nat.size q + 100) := by ring
      omega
    have hm := Nat.mul_le_mul_left 16 hsum
    have hr : 16 * ((Nat.size p + Nat.size q + 100) * (w.length + 1)) =
        16 * (Nat.size p + Nat.size q + 100) * (w.length + 1) := by ring
    dsimp only [B]; rw [← hr]; exact hm
  have hK2 : K + 2 ≤ 2 * (w.length + 1) := by omega
  have hmul : B * (K + 2) ≤ (16 * (Nat.size p + Nat.size q + 100) * (w.length + 1)) * (2 * (w.length + 1)) :=
    Nat.mul_le_mul hB_le hK2
  have heq : 2100 * ((16 * (Nat.size p + Nat.size q + 100) * (w.length + 1)) * (2 * (w.length + 1))) =
      67200 * (Nat.size p + Nat.size q + 100) * (w.length + 1) ^ 2 := by ring
  have h2100 := Nat.mul_le_mul_left 2100 hmul
  rw [heq] at h2100
  exact le_trans h2100 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

/-- Lutz (1992) `pspace`-martingale realization: for any rational `p / q ≤ 1 / 4` (`0 < q`),
the Borel–Cantelli martingale `bcMartingale (fun n => (p * 2 ^ n) / (q * n))` is a
`PSPACEMartingale` (computable in `O(|w|^2)` workspace). -/
theorem bcMartingale_quarterRatio_pspaceMartingale {p q : Nat} (hq : 0 < q) (hpq : 4 * p ≤ q) :
    PSPACEMartingale (bcMartingale (fun n => (p * 2 ^ n) / (q * n))) := by
  refine ⟨bcMartingale_isMartingale _, bcMartingaleProg (quarterRatioProg p q),
    70000 * (Nat.size p + Nat.size q + 100), 2, ?_, ?_⟩
  · intro w
    obtain ⟨num, den, hden, hq_eq, hval, _⟩ := bcMartingale_quarterRatio_eval hq hpq w
    exact ⟨num, den, hden, hval, hq_eq⟩
  · intro w
    obtain ⟨_, _, _, _, _, hsp⟩ := bcMartingale_quarterRatio_eval hq hpq w
    exact hsp

/-- Concrete 1-arg `WordProg` computing `n ↦ c * (n + 1) ^ d`. -/
def polySizeProg (c d : Nat) : WordProg :=
  .binOp .mulN (.cNat c) (.call1 powNatProg (.mkPair (.binOp .addN (.var 0) (.cNat 1)) (.cNat d)))

/-- `EvalBound` specification of `polySizeProg c d`. -/
theorem polySizeProg_evalBound (c d n : Nat) :
    let S := 16 * (Nat.size c + (d + 1) * (n + 1) + d + 20)
    EvalBound (polySizeProg c d) [.nat n] (.nat (c * (n + 1) ^ d)) ((d + 2) * S) S := by
  intro S
  let env : List Val := [.nat n]
  have hSdef : S = 16 * (Nat.size c + (d + 1) * (n + 1) + d + 20) := rfl
  have h1 : Nat.size 1 = 1 := by decide
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hn1_sz : Nat.size (n + 1) ≤ n + 1 := nat_size_le_self (n + 1)
  have hd_sz : Nat.size d ≤ d := nat_size_le_self d
  have hpow_sz : Nat.size ((n + 1) ^ d) ≤ d * (n + 1) + 1 := by
    have := nat_size_pow_le (n + 1) d
    have := Nat.mul_le_mul_left d hn1_sz
    omega
  have hmul_sz : Nat.size (c * (n + 1) ^ d) ≤ Nat.size c + d * (n + 1) + 1 := by
    have := nat_size_mul_le c ((n + 1) ^ d); omega
  have henv : envSize env = Nat.size n + 1 := by simp [env, envSize, valSize]
  have hn1 := ebAdd (ebVar 0 env (.nat n)) (evalBound_cNat 1 env) (S := 4 * (Nat.size c + (d + 1) * (n + 1) + d + 20))
    (by dsimp only [valSize]; nlinarith) (by dsimp only [valSize]; nlinarith)
    (by dsimp only [valSize]; nlinarith)
  have harg := evalBound_weaken
    (ebPairS hn1 (evalBound_cNat d env) (S := 6 * (Nat.size c + (d + 1) * (n + 1) + d + 20))
      (by linarith) (by dsimp only [valSize]; nlinarith) (by dsimp only [valSize]; nlinarith))
    (T' := 4 * (Nat.size c + (d + 1) * (n + 1) + d + 20))
    (S' := 6 * (Nat.size c + (d + 1) * (n + 1) + d + 20))
    (by dsimp only [valSize]; nlinarith) (Nat.le_refl _)
  have hpow_S : 8 * (d * Nat.size (n + 1) + Nat.size (n + 1) + Nat.size d + 10) ≤
      8 * (Nat.size c + (d + 1) * (n + 1) + d + 20) := by
    have := Nat.mul_le_mul_left d hn1_sz
    nlinarith
  have hcall := evalBound_weaken
    (ebCallS harg (powNatProg_evalBound (n + 1) d) (S := 12 * (Nat.size c + (d + 1) * (n + 1) + d + 20))
      (by linarith) (by nlinarith))
    (T' := 4 * (Nat.size c + (d + 1) * (n + 1) + d + 20) +
        (d + 1) * (8 * (Nat.size c + (d + 1) * (n + 1) + d + 20)) + 1)
    (S' := 12 * (Nat.size c + (d + 1) * (n + 1) + d + 20))
    (by have := Nat.mul_le_mul_left (d + 1) hpow_S; linarith) (Nat.le_refl _)
  have hres := ebMul (evalBound_cNat c env) hcall (S := S) (by nlinarith)
    (by dsimp only [valSize]; nlinarith) (by dsimp only [valSize]; nlinarith)
  refine evalBound_weaken hres ?_ (Nat.le_refl _)
  have hm1 : (d + 1) * (8 * (Nat.size c + (d + 1) * (n + 1) + d + 20)) ≤ (d + 1) * S :=
    Nat.mul_le_mul_left _ (by linarith)
  have hm2 : (d + 2) * S = (d + 1) * S + S := by ring
  dsimp only [valSize]
  nlinarith

private theorem circuitCodeBound_size_poly (k s : Nat) :
    Nat.size (circuitCodeBound k s) ≤ (s + 1) * (2 * (k + s) + 10) := by
  dsimp only [circuitCodeBound, gateRadix]
  have hW : Nat.size (k + s) ≤ k + s := nat_size_le_self (k + s)
  have h16 : Nat.size 16 = 5 := by decide
  have h2 : Nat.size 2 = 2 := by decide
  have h16W : Nat.size (16 * (k + s)) ≤ k + s + 5 := by have := nat_size_mul_le 16 (k + s); omega
  have hR : Nat.size (16 * (k + s) * (k + s)) ≤ 2 * (k + s) + 5 := by
    have := nat_size_mul_le (16 * (k + s)) (k + s); omega
  have hpow : Nat.size ((16 * (k + s) * (k + s)) ^ s) ≤ s * (2 * (k + s) + 5) + 1 := by
    have := nat_size_pow_le (16 * (k + s) * (k + s)) s
    have := Nat.mul_le_mul_left s hR
    omega
  have h2W : Nat.size (2 * (k + s)) ≤ k + s + 2 := by have := nat_size_mul_le 2 (k + s); omega
  have hhd : Nat.size (2 + 2 * (k + s)) ≤ k + s + 4 := by
    have := nat_size_add_le 2 (2 * (k + s)); omega
  have hmul : Nat.size ((2 + 2 * (k + s)) * (16 * (k + s) * (k + s)) ^ s) ≤
      (k + s + 4) + (s * (2 * (k + s) + 5) + 1) := by
    have := nat_size_mul_le (2 + 2 * (k + s)) ((16 * (k + s) * (k + s)) ^ s); omega
  have hexp : (s + 1) * (2 * (k + s) + 10) = s * (2 * (k + s) + 10) + (2 * (k + s) + 10) := by ring
  nlinarith

private theorem bcMartingale_poly_time_bound (c d wlen K : Nat)
    (hK_le_L : K ≤ Nat.log 2 (wlen + 2) + 1)
    (hw_lt_2L : wlen + 1 < 2 ^ (Nat.log 2 (wlen + 2) + 1)) :
    let L := Nat.log 2 (wlen + 2) + 1
    let C := 48 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) + 40
    let Smax : Nat := c * (L + 1) ^ d
    let E : Nat := (Smax + 1) * (2 * (L + Smax) + 10)
    let Mmax : Nat := 2 ^ E
    let Tmax : Nat := (d + 2) * (16 * (Nat.size c + (d + 1) * (L + 1) + d + 20))
    let B : Nat := wlen + E + Tmax + Smax + L + 100
    (K + 2) * (Tmax + (Mmax + 2) * ((wlen + 1) * ((Smax + 2) * (3100 * (B * (K + 2))))) +
      200 * (B * (K + 2))) ≤ 2 ^ (C * L ^ (2 * d + 2)) := by
  intro L C Smax E Mmax Tmax B
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hLPow : ∀ m ≤ 2 * d + 2, L ^ m ≤ L ^ (2 * d + 2) := fun m hm =>
    Nat.pow_le_pow_right hL_pos hm
  have h1_le_Lpow : 1 ≤ L ^ (2 * d + 2) := Nat.one_le_pow _ _ hL_pos
  have hL_le_Lpow : L ≤ L ^ (2 * d + 2) := by
    simpa [Nat.pow_one] using hLPow 1 (by omega)
  have hL1_d : (L + 1) ^ d ≤ 2 ^ d * L ^ d := by
    have : L + 1 ≤ 2 * L := by omega
    calc (L + 1) ^ d ≤ (2 * L) ^ d := Nat.pow_le_pow_left this d
      _ = 2 ^ d * L ^ d := Nat.mul_pow 2 L d
  have hSmax_le : Smax ≤ (c + 1) * 2 ^ d * L ^ d := by
    dsimp only [Smax]
    calc c * (L + 1) ^ d ≤ (c + 1) * (2 ^ d * L ^ d) := Nat.mul_le_mul (by omega) hL1_d
      _ = (c + 1) * 2 ^ d * L ^ d := by ring
  have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hL_d_pos : 1 ≤ L ^ d := Nat.one_le_pow _ _ hL_pos
  have hL_d_le : L ≤ L ^ (d + 1) := by
    have := Nat.pow_le_pow_right hL_pos (by omega : 1 ≤ d + 1); simpa using this
  have hS1_le : Smax + 1 ≤ 2 * (c + 1) * 2 ^ d * L ^ d := by
    have h1 : 1 ≤ (c + 1) * 2 ^ d := Nat.mul_pos (Nat.succ_pos c) h2d_pos
    have : 1 ≤ (c + 1) * 2 ^ d * L ^ d := Nat.mul_pos h1 hL_d_pos
    linarith
  have hLS_le : 2 * (L + Smax) + 10 ≤ 14 * (c + 1) * 2 ^ d * L ^ (d + 1) := by
    have h1 : L ≤ (c + 1) * 2 ^ d * L ^ (d + 1) := by
      calc L ≤ 1 * (1 * L ^ (d + 1)) := by simpa using hL_d_le
        _ ≤ (c + 1) * (2 ^ d * L ^ (d + 1)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul h2d_pos (Nat.le_refl _))
        _ = (c + 1) * 2 ^ d * L ^ (d + 1) := by ring
    have h2 : Smax ≤ (c + 1) * 2 ^ d * L ^ (d + 1) :=
      le_trans hSmax_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL_pos (Nat.le_succ d)))
    have h3 : 10 ≤ 10 * ((c + 1) * 2 ^ d * L ^ (d + 1)) := by
      have hp1 : 1 ≤ (c + 1) * 2 ^ d := Nat.mul_pos (Nat.succ_pos c) h2d_pos
      have hp2 : 1 ≤ L ^ (d + 1) := Nat.one_le_pow (d + 1) L hL_pos
      have : 1 ≤ (c + 1) * 2 ^ d * L ^ (d + 1) := Nat.mul_pos hp1 hp2
      omega
    linarith
  have hE_le : E ≤ 28 * (c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 2) := by
    dsimp only [E]
    have h1 := Nat.mul_le_mul hS1_le hLS_le
    have h2 : 2 * (c + 1) * 2 ^ d * L ^ d * (14 * (c + 1) * 2 ^ d * L ^ (d + 1)) =
        28 * (c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 1) := by
      have hpow2 : 2 ^ d * 2 ^ d = 2 ^ (2 * d) := by rw [← Nat.pow_add, two_mul]
      have hpowL : L ^ d * L ^ (d + 1) = L ^ (2 * d + 1) := by rw [← Nat.pow_add]; congr 1; omega
      calc 2 * (c + 1) * 2 ^ d * L ^ d * (14 * (c + 1) * 2 ^ d * L ^ (d + 1))
          = 28 * (c + 1) * (c + 1) * (2 ^ d * 2 ^ d) * (L ^ d * L ^ (d + 1)) := by ring
        _ = 28 * (c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 1) := by rw [hpow2, hpowL]
    have h3 : L ^ (2 * d + 1) ≤ L ^ (2 * d + 2) := hLPow (2 * d + 1) (by omega)
    exact le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_left _ h3)
  set Q : Nat := 8 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2)
  have hE_Q : E ≤ Q := by
    have h22 : 2 ^ (2 * d + 2) = 4 * 2 ^ (2 * d) := by rw [Nat.pow_add]; norm_num; ring
    have hd2 : 28 ≤ 8 * (d + 2) * 4 := by omega
    calc E ≤ 28 * ((c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 2)) := by
            have heq : 28 * (c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 2) =
                28 * ((c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 2)) := by ring
            rw [← heq]; exact hE_le
      _ ≤ (8 * (d + 2) * 4) * ((c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 2)) :=
            Nat.mul_le_mul_right _ hd2
      _ = Q := by dsimp only [Q]; rw [h22]; ring
  have hQ_pos : 64 * L ^ (2 * d + 2) ≤ Q := by
    have h2_2d2 : 4 ≤ 2 ^ (2 * d + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (2 * d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at this; exact this
    have hc1 : 1 ≤ (c + 1) * (c + 1) := Nat.mul_pos (Nat.succ_pos c) (Nat.succ_pos c)
    have h8c : 8 ≤ 8 * ((c + 1) * (c + 1)) := Nat.le_mul_of_pos_right 8 hc1
    have h16 : 16 ≤ 8 * ((c + 1) * (c + 1)) * (d + 2) :=
      le_trans (by decide : 16 ≤ 8 * 2) (Nat.mul_le_mul h8c (by omega))
    have hcoeff : 64 ≤ 8 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) := by
      have h64 : 64 ≤ 8 * ((c + 1) * (c + 1)) * (d + 2) * 2 ^ (2 * d + 2) :=
        le_trans (by decide : 64 ≤ 16 * 4) (Nat.mul_le_mul h16 h2_2d2)
      have heq : 8 * ((c + 1) * (c + 1)) * (d + 2) * 2 ^ (2 * d + 2) =
          8 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) := by ring
      rw [← heq]; exact h64
    exact Nat.mul_le_mul_right (L ^ (2 * d + 2)) hcoeff
  have hL_Q : L ≤ Q := by linarith
  have hSmax_Q : Smax ≤ Q := by
    have h2d_le : 2 ^ d ≤ 2 ^ (2 * d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLd_le : L ^ d ≤ L ^ (2 * d + 2) := hLPow d (by omega)
    have h1 : (c + 1) * 2 ^ d * L ^ d ≤ (c + 1) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h2d_le) hLd_le
    have h2 : (c + 1) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) ≤ Q := by
      have hfactor : c + 1 ≤ 8 * (c + 1) * (c + 1) * (d + 2) := by
        have hpos : 1 ≤ 8 * (c + 1) * (d + 2) :=
          Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos c)) (by omega)
        calc c + 1 ≤ (c + 1) * (8 * (c + 1) * (d + 2)) := Nat.le_mul_of_pos_right _ hpos
          _ = 8 * (c + 1) * (c + 1) * (d + 2) := by ring
      have hmul := Nat.mul_le_mul_right (2 ^ (2 * d + 2) * L ^ (2 * d + 2)) hfactor
      have hl : (c + 1) * (2 ^ (2 * d + 2) * L ^ (2 * d + 2)) =
          (c + 1) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) := by ring
      have hr : 8 * (c + 1) * (c + 1) * (d + 2) * (2 ^ (2 * d + 2) * L ^ (2 * d + 2)) = Q := by
        dsimp only [Q]; ring
      rw [← hl, ← hr]; exact hmul
    exact le_trans hSmax_le (le_trans h1 h2)
  have hTmax_50Q : Tmax ≤ 50 * Q := by
    have hc_sz : Nat.size c ≤ c := nat_size_le_self c
    have hinner : Nat.size c + (d + 1) * (L + 1) + d + 20 ≤ 23 * (c + 1) * (d + 2) * L := by
      have h1 : (d + 1) * (L + 1) ≤ 2 * (d + 2) * L := by nlinarith
      have hcdL : (c + 1) * (d + 2) * L ≥ (c + 1) * (d + 2) := Nat.le_mul_of_pos_right _ hL_pos
      have h2 : c + d + 20 ≤ 21 * ((c + 1) * (d + 2) * L) := by nlinarith
      have h3 : (d + 2) * L ≤ (c + 1) * (d + 2) * L := by
        have hsub : d + 2 ≤ (c + 1) * (d + 2) := Nat.le_mul_of_pos_left (d + 2) (Nat.succ_pos c)
        exact Nat.mul_le_mul_right L hsub
      linarith
    have hT1 : Tmax ≤ 368 * (c + 1) * (d + 2) * (d + 2) * L := by
      have hmul := Nat.mul_le_mul_left (16 * (d + 2)) hinner
      have hl : Tmax = 16 * (d + 2) * (Nat.size c + (d + 1) * (L + 1) + d + 20) := by
        dsimp only [Tmax]; ring
      have hr : 16 * (d + 2) * (23 * (c + 1) * (d + 2) * L) =
          368 * (c + 1) * (d + 2) * (d + 2) * L := by ring
      rw [hl, ← hr]; exact hmul
    have hd_pow : d + 2 ≤ 2 ^ (2 * d + 2) :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
    have hT2 : 368 * (c + 1) * (d + 2) * (d + 2) * L ≤
        368 * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hd_pow) hL_le_Lpow
    have hT3 : 368 * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) ≤ 50 * Q := by
      have hcoef : 368 * (c + 1) * (d + 2) ≤ 400 * (c + 1) * (c + 1) * (d + 2) := by
        have h1 : 368 ≤ 400 * (c + 1) :=
          le_trans (by decide : 368 ≤ 400 * 1) (Nat.mul_le_mul_left 400 (Nat.succ_pos c))
        have h2 := Nat.mul_le_mul_right ((c + 1) * (d + 2)) h1
        have heq1 : 368 * ((c + 1) * (d + 2)) = 368 * (c + 1) * (d + 2) := by ring
        have heq2 : 400 * (c + 1) * ((c + 1) * (d + 2)) = 400 * (c + 1) * (c + 1) * (d + 2) := by ring
        rw [← heq1, ← heq2]; exact h2
      have hmul := Nat.mul_le_mul_right (2 ^ (2 * d + 2) * L ^ (2 * d + 2)) hcoef
      have h50Q : 50 * Q = 400 * (c + 1) * (c + 1) * (d + 2) * (2 ^ (2 * d + 2) * L ^ (2 * d + 2)) := by
        dsimp only [Q]; ring
      have hlhs : 368 * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) =
          368 * (c + 1) * (d + 2) * (2 ^ (2 * d + 2) * L ^ (2 * d + 2)) := by ring
      rw [h50Q, hlhs]; exact hmul
    exact le_trans hT1 (le_trans hT2 hT3)
  have hQ_pow : Q ≤ 2 ^ Q := Nat.le_of_lt Nat.lt_two_pow_self
  have h2L_Q : 2 ^ L ≤ 2 ^ Q := Nat.pow_le_pow_right (by omega) hL_Q
  have hB_pow : B ≤ 2 ^ (Q + 9) := by
    have hB1 : B ≤ 2 ^ L + 153 * Q := by dsimp only [B]; linarith
    have h153 : 153 * Q ≤ 2 ^ (Q + 8) := by
      calc 153 * Q ≤ 2 ^ 8 * 2 ^ Q := Nat.mul_le_mul (by decide) hQ_pow
        _ = 2 ^ (Q + 8) := by rw [← Nat.pow_add, Nat.add_comm]
    have h2L8 : 2 ^ L ≤ 2 ^ (Q + 8) :=
      le_trans h2L_Q (Nat.pow_le_pow_right (by omega) (Nat.le_add_right Q 8))
    calc B ≤ 2 ^ (Q + 8) + 2 ^ (Q + 8) := by linarith
      _ = 2 ^ (Q + 9) := by rw [Nat.pow_succ]; ring
  have hK_le_L' : K ≤ L := hK_le_L
  have hK2_pow : K + 2 ≤ 2 ^ (Q + 2) :=
    le_trans (by linarith : K + 2 ≤ Q + 2) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hA_pow : B * (K + 2) ≤ 2 ^ (2 * Q + 11) := by
    calc B * (K + 2) ≤ 2 ^ (Q + 9) * 2 ^ (Q + 2) := Nat.mul_le_mul hB_pow hK2_pow
      _ = 2 ^ (2 * Q + 11) := by rw [← Nat.pow_add]; congr 1; ring
  have h3100A : 3100 * (B * (K + 2)) ≤ 2 ^ (2 * Q + 23) := by
    calc 3100 * (B * (K + 2)) ≤ 2 ^ 12 * 2 ^ (2 * Q + 11) := Nat.mul_le_mul (by decide) hA_pow
      _ = 2 ^ (2 * Q + 23) := by rw [← Nat.pow_add]; congr 1; ring
  have hSmax2_pow : Smax + 2 ≤ 2 ^ (Q + 2) :=
    le_trans (by linarith : Smax + 2 ≤ Q + 2) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hMmax2_pow : Mmax + 2 ≤ 2 ^ (Q + 1) := by
    have hME : Mmax ≤ 2 ^ Q := Nat.pow_le_pow_right (by omega) hE_Q
    have h2Q : 2 ≤ 2 ^ Q := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ Q := Nat.pow_le_pow_right (by omega) (by linarith)
    calc Mmax + 2 ≤ 2 ^ Q + 2 ^ Q := by linarith
      _ = 2 ^ (Q + 1) := by rw [Nat.pow_succ]; ring
  have hmid_pow : (Mmax + 2) * ((wlen + 1) * ((Smax + 2) * (3100 * (B * (K + 2))))) ≤
      2 ^ (5 * Q + 26) := by
    have h1 := Nat.mul_le_mul hSmax2_pow h3100A
    have h2 := Nat.mul_le_mul (le_trans (Nat.le_of_lt hw_lt_2L) h2L_Q) h1
    have h3 := Nat.mul_le_mul hMmax2_pow h2
    refine le_trans h3 ?_
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by linarith)
  have hT_pow : Tmax ≤ 2 ^ (5 * Q + 26) := by
    calc Tmax ≤ 50 * Q := hTmax_50Q
      _ ≤ 2 ^ 6 * 2 ^ Q := Nat.mul_le_mul (by decide) hQ_pow
      _ = 2 ^ (Q + 6) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ (5 * Q + 26) := Nat.pow_le_pow_right (by omega) (by linarith)
  have h200A_pow : 200 * (B * (K + 2)) ≤ 2 ^ (5 * Q + 26) :=
    le_trans (Nat.mul_le_mul_right _ (by decide : 200 ≤ 3100))
      (le_trans h3100A (Nat.pow_le_pow_right (by omega) (by linarith)))
  have hinner_pow :
      Tmax + (Mmax + 2) * ((wlen + 1) * ((Smax + 2) * (3100 * (B * (K + 2))))) +
        200 * (B * (K + 2)) ≤ 2 ^ (5 * Q + 28) := by
    have h3 : 3 * 2 ^ (5 * Q + 26) ≤ 2 ^ 2 * 2 ^ (5 * Q + 26) := Nat.mul_le_mul_right _ (by decide)
    have heq : 2 ^ 2 * 2 ^ (5 * Q + 26) = 2 ^ (5 * Q + 28) := by rw [← Nat.pow_add]; congr 1; ring
    linarith
  have htot_pow :
      (K + 2) * (Tmax + (Mmax + 2) * ((wlen + 1) * ((Smax + 2) * (3100 * (B * (K + 2))))) +
        200 * (B * (K + 2))) ≤ 2 ^ (6 * Q + 30) := by
    calc (K + 2) * (Tmax + (Mmax + 2) * ((wlen + 1) * ((Smax + 2) * (3100 * (B * (K + 2))))) +
          200 * (B * (K + 2)))
        ≤ 2 ^ (Q + 2) * 2 ^ (5 * Q + 28) := Nat.mul_le_mul hK2_pow hinner_pow
      _ = 2 ^ (6 * Q + 30) := by rw [← Nat.pow_add]; congr 1; ring
  refine le_trans htot_pow (Nat.pow_le_pow_right (by omega) ?_)
  have h6Q : 6 * Q = 48 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) := by
    dsimp only [Q]; ring
  have hCdef : C * L ^ (2 * d + 2) =
      48 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) + 40 * L ^ (2 * d + 2) := by
    dsimp only [C]; ring
  linarith

private theorem bcMartingale_poly_eval (c d : Nat) (w : Prefix) :
    let L := Nat.log 2 (w.length + 2) + 1
    let C := 48 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) + 40
    ∃ num den : Nat, 0 < den ∧
      bcMartingale (fun n => c * (n + 1) ^ d) w = (num : ℚ) / (den : ℚ) ∧
      progVal (bcMartingaleProg (polySizeProg c d)) [.word w] = .pair (.nat num) (.nat den) ∧
      progTime (bcMartingaleProg (polySizeProg c d)) [.word w] ≤ 2 ^ (C * L ^ (2 * d + 2)) := by
  intro L C
  let K := sliceOf w.length
  have hK_le_L : K ≤ L := by
    dsimp only [K, sliceOf, L]
    exact le_trans (Nat.log_mono_right (by omega : w.length + 1 ≤ w.length + 2)) (Nat.le_succ _)
  have hw_lt_2L : w.length + 1 < 2 ^ L := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (w.length + 2)
    dsimp only [L]; omega
  let Smax : Nat := c * (L + 1) ^ d
  let E : Nat := (Smax + 1) * (2 * (L + Smax) + 10)
  let Mmax : Nat := 2 ^ E
  let Tmax : Nat := (d + 2) * (16 * (Nat.size c + (d + 1) * (L + 1) + d + 20))
  let B : Nat := w.length + E + Tmax + Smax + L + 100
  have hspec : ∀ k ≤ K, ∃ Ts Ss,
      EvalBound (polySizeProg c d) [.nat k] (.nat (c * (k + 1) ^ d)) Ts Ss ∧
      Ts ≤ Tmax ∧ Ss ≤ B ∧ c * (k + 1) ^ d ≤ Smax ∧ Smax ≤ B ∧
      circuitCodeBound k (c * (k + 1) ^ d) ≤ Mmax ∧
      k + 2 + Nat.size (circuitCodeBound k (c * (k + 1) ^ d)) ≤ B := by
    intro k hk
    have hk_le_L : k ≤ L := le_trans hk hK_le_L
    have hsk_le : c * (k + 1) ^ d ≤ Smax :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    have hsz_cb : Nat.size (circuitCodeBound k (c * (k + 1) ^ d)) ≤ E := by
      have h1 := circuitCodeBound_size_poly k (c * (k + 1) ^ d)
      exact le_trans h1 (Nat.mul_le_mul (by omega) (by omega))
    have hcb_le : circuitCodeBound k (c * (k + 1) ^ d) ≤ Mmax :=
      le_trans (Nat.le_of_lt (Nat.lt_size_self _)) (Nat.pow_le_pow_right (by omega) hsz_cb)
    have hSprog : 16 * (Nat.size c + (d + 1) * (k + 1) + d + 20) ≤
        16 * (Nat.size c + (d + 1) * (L + 1) + d + 20) := by
      have := Nat.mul_le_mul_left (d + 1) (by omega : k + 1 ≤ L + 1); linarith
    refine ⟨_, _, polySizeProg_evalBound c d k, Nat.mul_le_mul_left (d + 2) hSprog, ?_,
      hsk_le, by dsimp only [B]; omega, hcb_le, by dsimp only [B]; omega⟩
    have h1 : 16 * (Nat.size c + (d + 1) * (L + 1) + d + 20) ≤ Tmax :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [B]; linarith
  obtain ⟨num, den, hden, hq_eq, heb⟩ := bcMartingaleProg_evalBound (polySizeProg c d)
    (fun n => c * (n + 1) ^ d) w B Tmax Mmax Smax hspec
    (by
      change (K + 1) * B + K + w.length + 40 ≤ B * (K + 2)
      have heq : B * (K + 2) = (K + 1) * B + B := by ring
      have hKw : K + w.length + 40 ≤ B := by dsimp only [B]; omega
      omega) (by dsimp only [B]; omega)
  exact ⟨num, den, hden, hq_eq, heb.1,
    le_trans heb.2.1 (bcMartingale_poly_time_bound c d w.length K hK_le_L hw_lt_2L)⟩

/-- For every polynomial circuit size bound `s(n) = c * (n + 1)^d`, the Borel–Cantelli martingale
`bcMartingale s` is a `p2Martingale` (quasipolynomial time `2 ^ (C * (log(|w|+2)+1)^(2d+2))`). -/
theorem bcMartingale_poly_p2Martingale (c d : Nat) :
    p2Martingale (bcMartingale (fun n => c * (n + 1) ^ d)) := by
  refine ⟨bcMartingale_isMartingale _, bcMartingaleProg (polySizeProg c d),
    48 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) + 40, 2 * d + 2,
    fun w => ?_, fun w => ?_⟩
  · obtain ⟨num, den, hden, hq, hv, _⟩ := bcMartingale_poly_eval c d w
    exact ⟨num, den, hden, hv, hq⟩
  · obtain ⟨_, _, _, _, _, ht⟩ := bcMartingale_poly_eval c d w
    exact ht

end PNP.Lutz92AEHighCircuitMeasureCore
