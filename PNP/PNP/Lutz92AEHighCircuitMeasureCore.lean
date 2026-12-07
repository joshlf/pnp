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

private theorem filter_split_bool {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter fun x => p x && (q x == false)).length +
    (xs.filter fun x => p x && (q x == true)).length =
    (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases p x <;> cases q x
      · exact ih
      · exact ih
      · simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte,
          show (false == true) = false from rfl, Bool.false_eq_true, List.length_cons]
        rw [Nat.add_right_comm, ih]
      · simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte,
          show (true == false) = false from rfl, Bool.false_eq_true, List.length_cons]
        rw [← Nat.add_assoc, ih]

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
  · simp [sliceMartingale, h5, one_add_one_eq_two]
  · by_cases hlt : w.length < sliceStart n
    · rw [sliceMartingale_before_start (Nat.le_of_lt hlt),
        sliceMartingale_before_start (by simp only [List.length_append, List.length_singleton]; exact hlt),
        sliceMartingale_before_start (by simp only [List.length_append, List.length_singleton]; exact hlt)]
      exact one_add_one_eq_two.trans (mul_one _).symm
    · by_cases hmid : w.length < sliceEnd n
      · have hlo : sliceStart n ≤ w.length := Nat.le_of_not_lt hlt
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
            rw [← hsplit, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ u.length) 2,
              Nat.mul_assoc, Nat.mul_assoc]
          exact_mod_cast hnat
        rw [hnum, mul_div_assoc]
      · have hge : sliceEnd n ≤ w.length := Nat.le_of_not_lt hmid
        unfold sliceMartingale
        simp only [h5, ↓reduceIte]
        rw [slicePrefix_append_after hge false, slicePrefix_append_after hge true, two_mul]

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
  rw [h1, add_assoc]
  congr 1
  rw [pow_succ', ← add_div, one_add_one_eq_two, div_mul_eq_div_div, div_self two_ne_zero, one_div]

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

private theorem list_sum_nonneg : ∀ {xs : List ℚ}, (∀ y ∈ xs, 0 ≤ y) → 0 ≤ xs.sum
  | [], _ => le_refl 0
  | a :: tl, h => by
      simp only [List.sum_cons]
      exact add_nonneg (h a List.mem_cons_self)
        (list_sum_nonneg fun y hy => h y (List.mem_cons_of_mem a hy))

/-- `bcMartingale s w` is nonnegative for every prefix `w`. -/
theorem bcMartingale_nonneg (s : Nat → Nat) (w : Prefix) : 0 ≤ bcMartingale s w := by
  unfold bcMartingale bcPartial
  refine add_nonneg (list_sum_nonneg fun x hx => ?_) (by positivity)
  rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
  exact div_nonneg (sliceMartingale_nonneg k (s k) w) (by positivity)

private theorem list_sum_map_add {α : Type} (f g : α → ℚ) (xs : List α) :
    (xs.map f).sum + (xs.map g).sum = (xs.map fun x => f x + g x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih, add_add_add_comm]

private theorem list_sum_map_mul_left {α : Type} (c : ℚ) (f : α → ℚ) (xs : List α) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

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
  rw [add_add_add_comm, hsum, ← two_mul, mul_add]

private theorem mem_le_list_sum_of_nonneg {x : ℚ} {xs : List ℚ}
    (hnn : ∀ y ∈ xs, 0 ≤ y) (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_add_of_nonneg_right
          (list_sum_nonneg fun y hy => hnn y (List.mem_cons_of_mem x hy))
      · exact le_add_of_nonneg_of_le (hnn a List.mem_cons_self)
          (ih (fun y hy => hnn y (List.mem_cons_of_mem a hy)) hmem)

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
  exact le_add_of_le_of_nonneg hle (by positivity)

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
    rw [charPrefix_length, sliceOf_sliceEnd]; exact Nat.le_succ n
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
  exact hpow_eq ▸ le_trans hdiv hterm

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
  refine ⟨sliceEnd n, le_trans (Nat.cast_le.mpr hB_le_pow) hgain⟩

/-! ## Section 2: Concrete `WordProg` Realization (`PSPACEMartingale` and `p2Martingale`) -/

private theorem nat_size_pow_le (base : Nat) (k : Nat) :
    Nat.size (base ^ k) ≤ k * Nat.size base + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ, Nat.succ_mul]
      exact le_trans (nat_size_mul_le (base ^ k) base)
        (by rw [Nat.add_right_comm]; exact Nat.add_le_add_right ih _)

private theorem nat_size_le_self (x : Nat) : Nat.size x ≤ x :=
  nat_size_le_of_lt_two_pow Nat.lt_two_pow_self

private theorem nat_size_pow2 (k : Nat) : Nat.size (2 ^ k) = k + 1 := by
  have h1 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
  have h2 : Nat.size (2 ^ k) ≤ k + 1 := nat_size_le_of_lt_two_pow h1
  have h3 : 2 ^ k < 2 ^ Nat.size (2 ^ k) := Nat.lt_size_self (2 ^ k)
  have h4 : k < Nat.size (2 ^ k) := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h3
  omega

local macro "vsω" : tactic => `(tactic| ((try dsimp only [valSize]); omega))

private theorem ebVar (i : Nat) (env : List Val) (v : Val) (h : env.getD i (.nat 0) = v := by rfl) :
    EvalBound (.var i) env v (valSize v + 1) (envSize env + valSize v) := by
  rw [← h]; exact evalBound_var i env

private theorem ebFst {a : WordProg} {env : List Val} {v₁ v₂ : Val} {ta sa S : Nat}
    (ha : EvalBound a env (.pair v₁ v₂) ta sa)
    (h1 : sa ≤ S := by vsω) (h2 : envSize env + valSize v₁ ≤ S := by vsω) :
    EvalBound (.unOp .fstOp a) env v₁ (ta + valSize v₁ + 1) S :=
  evalBound_weaken (evalBound_unOp .fstOp ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebSnd {a : WordProg} {env : List Val} {v₁ v₂ : Val} {ta sa S : Nat}
    (ha : EvalBound a env (.pair v₁ v₂) ta sa)
    (h1 : sa ≤ S := by vsω) (h2 : envSize env + valSize v₂ ≤ S := by vsω) :
    EvalBound (.unOp .sndOp a) env v₂ (ta + valSize v₂ + 1) S :=
  evalBound_weaken (evalBound_unOp .sndOp ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebPow2 {a : WordProg} {env : List Val} {n ta sa S : Nat}
    (ha : EvalBound a env (.nat n) ta sa)
    (h1 : sa ≤ S := by vsω) (h2 : envSize env + valSize (.nat (2 ^ n)) ≤ S := by vsω) :
    EvalBound (.unOp .pow2Nat a) env (.nat (2 ^ n)) (ta + valSize (.nat (2 ^ n)) + 1) S :=
  evalBound_weaken (evalBound_unOp .pow2Nat ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebLog2 {a : WordProg} {env : List Val} {n ta sa S : Nat}
    (ha : EvalBound a env (.nat n) ta sa)
    (h1 : sa ≤ S := by vsω) (h2 : envSize env + valSize (.nat (Nat.log 2 n)) ≤ S := by vsω) :
    EvalBound (.unOp .log2Nat a) env (.nat (Nat.log 2 n))
      (ta + valSize (.nat (Nat.log 2 n)) + 1) S :=
  evalBound_weaken (evalBound_unOp .log2Nat ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebWordLen {a : WordProg} {env : List Val} {w : Word} {ta sa S : Nat}
    (ha : EvalBound a env (.word w) ta sa)
    (h1 : sa ≤ S := by vsω) (h2 : envSize env + valSize (.nat w.length) ≤ S := by vsω) :
    EvalBound (.unOp .wordLen a) env (.nat w.length) (ta + valSize (.nat w.length) + 1) S :=
  evalBound_weaken (evalBound_unOp .wordLen ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebNatToWord {a : WordProg} {env : List Val} {n ta sa S : Nat}
    (ha : EvalBound a env (.nat n) ta sa)
    (h1 : sa ≤ S := by vsω) (h2 : envSize env + valSize (.word (natToWord n)) ≤ S := by vsω) :
    EvalBound (.unOp .natToWordOp a) env (.word (natToWord n))
      (ta + valSize (.word (natToWord n)) + 1) S :=
  evalBound_weaken (evalBound_unOp .natToWordOp ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebAdd {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize (.nat x) + sb ≤ S := by vsω)
    (h3 : envSize env + valSize (.nat (x + y)) ≤ S := by vsω) :
    EvalBound (.binOp .addN a b) env (.nat (x + y)) (ta + tb + valSize (.nat (x + y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .addN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebSub {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize (.nat x) + sb ≤ S := by vsω)
    (h3 : envSize env + valSize (.nat (x - y)) ≤ S := by vsω) :
    EvalBound (.binOp .subN a b) env (.nat (x - y)) (ta + tb + valSize (.nat (x - y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .subN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebMul {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize (.nat x) + sb ≤ S := by vsω)
    (h3 : envSize env + valSize (.nat (x * y)) ≤ S := by vsω) :
    EvalBound (.binOp .mulN a b) env (.nat (x * y)) (ta + tb + valSize (.nat (x * y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .mulN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebDiv {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize (.nat x) + sb ≤ S := by vsω)
    (h3 : envSize env + valSize (.nat (x / y)) ≤ S := by vsω) :
    EvalBound (.binOp .divN a b) env (.nat (x / y)) (ta + tb + valSize (.nat (x / y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .divN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebMod {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize (.nat x) + sb ≤ S := by vsω)
    (h3 : envSize env + valSize (.nat (x % y)) ≤ S := by vsω) :
    EvalBound (.binOp .modN a b) env (.nat (x % y)) (ta + tb + valSize (.nat (x % y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .modN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebLtN {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize (.nat x) + sb ≤ S := by vsω) (h3 : envSize env + 1 ≤ S := by omega) :
    EvalBound (.binOp .ltN a b) env (.bool (decide (x < y))) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .ltN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebEqVal {a b : WordProg} {env : List Val} {va vb : Val} {ta sa tb sb S : Nat}
    (ha : EvalBound a env va ta sa) (hb : EvalBound b env vb tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize va + sb ≤ S := by vsω) (h3 : envSize env + 1 ≤ S := by omega) :
    EvalBound (.binOp .eqVal a b) env (.bool (decide (va = vb))) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .eqVal ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebAndB {a b : WordProg} {env : List Val} {x y : Bool} {ta sa tb sb S : Nat}
    (ha : EvalBound a env (.bool x) ta sa) (hb : EvalBound b env (.bool y) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : 1 + sb ≤ S := by omega) (h3 : envSize env + 1 ≤ S := by omega) :
    EvalBound (.binOp .andB a b) env (.bool (x && y)) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .andB ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebXorB {a b : WordProg} {env : List Val} {x y : Bool} {ta sa tb sb S : Nat}
    (ha : EvalBound a env (.bool x) ta sa) (hb : EvalBound b env (.bool y) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : 1 + sb ≤ S := by omega) (h3 : envSize env + 1 ≤ S := by omega) :
    EvalBound (.binOp .xorB a b) env (.bool (xor x y)) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .xorB ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebGetBit {a b : WordProg} {env : List Val} {w : Word} {i ta sa tb sb S : Nat}
    (ha : EvalBound a env (.word w) ta sa) (hb : EvalBound b env (.nat i) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize (.word w) + sb ≤ S := by vsω) (h3 : envSize env + 1 ≤ S := by omega) :
    EvalBound (.binOp .getBit a b) env (.bool (w.getD i false)) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .getBit ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebSnocBit {a b : WordProg} {env : List Val} {w : Word} {x : Bool}
    {ta sa tb sb S : Nat}
    (ha : EvalBound a env (.word w) ta sa) (hb : EvalBound b env (.bool x) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize (.word w) + sb ≤ S := by vsω)
    (h3 : envSize env + valSize (.word (w ++ [x])) ≤ S := by vsω) :
    EvalBound (.binOp .snocBit a b) env (.word (w ++ [x]))
      (ta + tb + valSize (.word (w ++ [x])) + 1) S :=
  evalBound_weaken (evalBound_binOp .snocBit ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebTakeW {a b : WordProg} {env : List Val} {w : Word} {i ta sa tb sb S : Nat}
    (ha : EvalBound a env (.word w) ta sa) (hb : EvalBound b env (.nat i) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize (.word w) + sb ≤ S := by vsω)
    (h3 : envSize env + valSize (.word (w.take i)) ≤ S := by vsω) :
    EvalBound (.binOp .takeW a b) env (.word (w.take i))
      (ta + tb + valSize (.word (w.take i)) + 1) S :=
  evalBound_weaken (evalBound_binOp .takeW ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebDropW {a b : WordProg} {env : List Val} {w : Word} {i ta sa tb sb S : Nat}
    (ha : EvalBound a env (.word w) ta sa) (hb : EvalBound b env (.nat i) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize (.word w) + sb ≤ S := by vsω)
    (h3 : envSize env + valSize (.word (w.drop i)) ≤ S := by vsω) :
    EvalBound (.binOp .dropW a b) env (.word (w.drop i))
      (ta + tb + valSize (.word (w.drop i)) + 1) S :=
  evalBound_weaken (evalBound_binOp .dropW ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebTestBit {a b : WordProg} {env : List Val} {x i ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat i) tb sb)
    (h1 : sa ≤ S := by vsω) (h2 : valSize (.nat x) + sb ≤ S := by vsω) (h3 : envSize env + 1 ≤ S := by omega) :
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
    (h1 : sa ≤ S := by vsω) (h2 : valSize va + sb ≤ S := by vsω)
    (h3 : envSize env + (valSize va + valSize vb + 1) ≤ S := by vsω) :
    EvalBound (.mkPair a b) env (.pair va vb) (ta + tb + (valSize va + valSize vb + 1) + 1) S :=
  evalBound_weaken (evalBound_mkPair ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebCallS {f a : WordProg} {env : List Val} {va vf : Val} {ta sa tf sf S : Nat}
    (ha : EvalBound a env va ta sa) (hf : EvalBound f [va] vf tf sf)
    (h1 : sa ≤ S := by vsω) (h2 : envSize env + sf ≤ S := by omega) :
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

private theorem ebWkT {p : WordProg} {env : List Val} {v : Val} {t t' s : Nat}
    (h : EvalBound p env v t s) (ht : t ≤ t') : EvalBound p env v t' s :=
  evalBound_weaken h ht (Nat.le_refl s)

private theorem ebWkS {p : WordProg} {env : List Val} {v : Val} {t s s' : Nat}
    (h : EvalBound p env v t s) (hs : s ≤ s') : EvalBound p env v t s' :=
  evalBound_weaken h (Nat.le_refl t) hs

/-- Closed 1-arg `WordProg` on `.pair (.nat base) (.nat e)` computing `.nat (base ^ e)`. -/
def powNatProg : WordProg :=
  .forLoop (.unOp .sndOp (.var 0)) (.cNat 1)
    (.binOp .mulN (.var 0) (.unOp .fstOp (.var 2)))

private theorem powNatProg_evalBound_aux (base e S : Nat)
    (hS : S = 8 * (e * Nat.size base + Nat.size base + Nat.size e + 10)) :
    EvalBound powNatProg [.pair (.nat base) (.nat e)] (.nat (base ^ e)) ((e + 1) * S) S := by
  let env : List Val := [.pair (.nat base) (.nat e)]
  have h1 : Nat.size 1 = 1 := rfl
  have henv : envSize env = Nat.size base + Nat.size e + 3 := by simp [env, envSize, valSize]; ac_rfl
  have hb := ebSnd (ebVar 0 env (.pair (.nat base) (.nat e))) (S := S)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hi := evalBound_cNat 1 env
  let Inv : Nat → Val → Prop := fun idx acc => acc = .nat (base ^ idx)
  have hloop := ebForLoopS (T_step := S) (S_step := S) Inv hb hi rfl
    (Nat.le_refl S) (by omega)
    (fun idx acc hlt hacc => by
      subst hacc
      have hidx_le : Nat.size idx ≤ Nat.size e := Nat.size_le_size (Nat.le_of_lt hlt)
      have hmul_idx : idx * Nat.size base ≤ e * Nat.size base :=
        Nat.mul_le_mul_right (Nat.size base) (Nat.le_of_lt hlt)
      have hs1 : Nat.size (base ^ idx) ≤ e * Nat.size base + 1 :=
        le_trans (nat_size_pow_le base idx) (Nat.add_le_add_right hmul_idx 1)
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
  refine ebWkT hev ?_
  rw [Nat.succ_mul, Nat.add_comm (e * S) S]
  dsimp only [valSize]
  omega

/-- `EvalBound` specification of `powNatProg`. -/
theorem powNatProg_evalBound (base e : Nat) :
    let S := 8 * (e * Nat.size base + Nat.size base + Nat.size e + 10)
    EvalBound powNatProg [.pair (.nat base) (.nat e)] (.nat (base ^ e)) ((e + 1) * S) S :=
  powNatProg_evalBound_aux base e _ rfl

/-- Closed 1-arg `WordProg` on `.pair (.nat n) (.nat s)` computing `.nat (circuitCodeBound n s)`. -/
def circuitCodeBoundProg : WordProg :=
  .letIn (.binOp .addN (.unOp .fstOp (.var 0)) (.unOp .sndOp (.var 0)))
    (.letIn (.binOp .mulN (.binOp .mulN (.cNat 16) (.var 0)) (.var 0))
      (.binOp .mulN
        (.binOp .addN (.cNat 2) (.binOp .mulN (.cNat 2) (.var 1)))
        (.call1 powNatProg (.mkPair (.var 0) (.unOp .sndOp (.var 2))))))

private theorem circuitCodeBoundProg_evalBound_aux (n s B W R : Nat)
    (hB : B = s * (2 * Nat.size (n + s) + 6) + Nat.size n + Nat.size s + 20)
    (hW : W = n + s) (hR : R = 16 * W * W) :
    EvalBound circuitCodeBoundProg [.pair (.nat n) (.nat s)]
      (.nat (circuitCodeBound n s)) ((s + 2) * (32 * B)) (32 * B) := by
  have h16 : Nat.size 16 = 5 := rfl
  have h2 : Nat.size 2 = 2 := rfl
  have hW_sz : Nat.size W ≤ Nat.size n + Nat.size s + 1 :=
    hW ▸ le_trans (nat_size_add_le n s) (Nat.add_le_add_right (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) 1)
  have h16W_sz : Nat.size (16 * W) ≤ Nat.size W + 5 := by have := nat_size_mul_le 16 W; omega
  have hR_sz : Nat.size R ≤ 2 * Nat.size W + 5 := hR ▸ le_trans (nat_size_mul_le (16 * W) W) (by omega)
  have h2W_sz : Nat.size (2 * W) ≤ Nat.size W + 2 := by have := nat_size_mul_le 2 W; omega
  have hhead_sz : Nat.size (2 + 2 * W) ≤ Nat.size W + 4 := by have := nat_size_add_le 2 (2 * W); omega
  have hpow_sz : Nat.size (R ^ s) ≤ s * (2 * Nat.size W + 5) + 1 :=
    le_trans (nat_size_pow_le R s) (Nat.add_le_add_right (Nat.mul_le_mul_left s hR_sz) 1)
  have hcb_sz : Nat.size ((2 + 2 * W) * R ^ s) ≤ (Nat.size W + 4) + (s * (2 * Nat.size W + 5) + 1) :=
    le_trans (nat_size_mul_le (2 + 2 * W) (R ^ s)) (Nat.add_le_add hhead_sz hpow_sz)
  have hBsplit : s * (2 * Nat.size W + 6) = s * (2 * Nat.size W + 5) + s := by rw [Nat.mul_add s _ 1, Nat.mul_one]
  have hB_ge : s * (2 * Nat.size W + 5) + s + Nat.size n + Nat.size s + 20 ≤ B := by rw [hB, ← hW, hBsplit]
  let env0 : List Val := [.pair (.nat n) (.nat s)]
  have henv0 : envSize env0 ≤ B := by dsimp only [env0, envSize, valSize]; omega
  have hf0 := ebFst (ebVar 0 env0 (.pair (.nat n) (.nat s))) (S := 4 * B)
  have hs0 := ebSnd (ebVar 0 env0 (.pair (.nat n) (.nat s))) (S := 4 * B)
  have h1 := ebWkT (ebAdd hf0 hs0 (S := 6 * B) (by omega) (by vsω) (by rw [← hW]; vsω))
    (t' := 6 * B) (by rw [← hW]; vsω)
  have h1_s : EvalBound (.binOp .addN (.unOp .fstOp (.var 0)) (.unOp .sndOp (.var 0))) env0 (.nat W) (6 * B) (32 * B) :=
    hW ▸ ebWkS h1 (by omega)
  let env1 : List Val := .nat W :: env0
  have henv1 : envSize env1 ≤ 2 * B := by dsimp only [env1, envSize, valSize]; omega
  have h16w := ebMul (evalBound_cNat 16 env1) (ebVar 0 env1 (.nat W)) (S := 6 * B)
  have h2e : EvalBound (.binOp .mulN (.binOp .mulN (.cNat 16) (.var 0)) (.var 0)) env1 (.nat R) (7 * B) (32 * B) :=
    hR ▸ ebWkT (ebMul h16w (ebVar 0 env1 (.nat W)) (S := 32 * B) (by omega) (by vsω) (by rw [← hR]; vsω))
      (t' := 7 * B) (by rw [← hR]; vsω)
  let env2 : List Val := .nat R :: env1
  have henv2 : envSize env2 ≤ 4 * B := by dsimp only [env2, envSize, valSize]; omega
  have h2w := ebMul (evalBound_cNat 2 env2) (ebVar 1 env2 (.nat W)) (S := 6 * B)
  have h3a := ebWkT (ebAdd (evalBound_cNat 2 env2) h2w (S := 10 * B)) (t' := 5 * B) (by vsω)
  have hsnd2 := ebSnd (ebVar 2 env2 (.pair (.nat n) (.nat s))) (S := 6 * B)
  have h3arg := ebPairS (ebVar 0 env2 (.nat R)) hsnd2 (S := 12 * B)
  have hS_pow : 8 * (s * Nat.size R + Nat.size R + Nat.size s + 10) ≤ 24 * B := by
    have hS3 : s * Nat.size R + Nat.size R + Nat.size s + 10 ≤ 3 * B := by have := Nat.mul_le_mul_left s hR_sz; omega
    exact le_trans (Nat.mul_le_mul_left 8 hS3) (by rw [← Nat.mul_assoc])
  have h3b := ebWkT (ebCallS h3arg (powNatProg_evalBound R s) (S := 30 * B))
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (s + 1) hS_pow) _) 1)
  have h3 := ebMul h3a h3b (S := 32 * B)
  have hfull := ebLetS h1_s (ebLetS h2e h3)
  have hcb_eq : (2 + 2 * W) * R ^ s = circuitCodeBound n s := by
    dsimp only [circuitCodeBound, gateRadix]; rw [← hW, ← hR]
  have hfull' : EvalBound circuitCodeBoundProg [.pair (.nat n) (.nat s)]
      (.nat ((2 + 2 * W) * R ^ s)) ((s + 2) * (32 * B)) (32 * B) := by
    refine ebWkT hfull ?_
    have h1s : (s + 1) * (24 * B) = 24 * B + s * (24 * B) := by rw [Nat.succ_mul, Nat.add_comm]
    have hs_le : s * (24 * B) ≤ s * (32 * B) := Nat.mul_le_mul_left s (by omega)
    have hm2 : (s + 2) * (32 * B) = 64 * B + s * (32 * B) := by rw [Nat.add_mul, Nat.add_comm, ← Nat.mul_assoc]
    rw [h1s, hm2]; vsω
  exact hcb_eq ▸ hfull'

/-- `EvalBound` specification of `circuitCodeBoundProg`. -/
theorem circuitCodeBoundProg_evalBound (n s : Nat) :
    EvalBound circuitCodeBoundProg [.pair (.nat n) (.nat s)]
      (.nat (circuitCodeBound n s))
      ((s + 2) * (32 * (s * (2 * Nat.size (n + s) + 6) + Nat.size n + Nat.size s + 20)))
      (32 * (s * (2 * Nat.size (n + s) + 6) + Nat.size n + Nat.size s + 20)) :=
  circuitCodeBoundProg_evalBound_aux n s _ (n + s) _ rfl rfl rfl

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

private theorem ebIfBit (i k S : Nat) (env : List Val) (x : Bool) (h : env.getD i (.nat 0) = .bool x)
    (hk : Nat.size k + 1 ≤ 3) (hS : envSize env + 3 ≤ S) :
    EvalBound (.ifThenElse (.var i) (.cNat k) (.cNat 0)) env (.nat (if x then k else 0)) 10 S := by
  have hb : valSize (.bool x) ≤ 3 := by cases x <;> decide
  have hc := evalBound_weaken (ebVar i env (.bool x) h) (Nat.le_refl _) (le_trans (Nat.add_le_add_left hb _) hS)
  cases x
  · have h0 : Nat.size 0 = 0 := rfl
    exact evalBound_weaken (ebIfFalseS hc rfl (evalBound_weaken (evalBound_cNat 0 env) (Nat.le_refl _)
        (by rw [Nat.add_assoc]; exact le_trans (Nat.add_le_add_left (by decide) _) hS)))
      (by dsimp only [valSize]; rw [h0]; omega) (Nat.le_refl _)
  · exact evalBound_weaken (ebIfTrueS hc rfl (evalBound_weaken (evalBound_cNat k env) (Nat.le_refl _)
        (by rw [Nat.add_assoc]; exact le_trans (Nat.add_le_add_left hk _) hS)))
      (by vsω) (Nat.le_refl _)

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
  have hf4' : envSize f4 ≤ 15 * B := hf4_sz
  have hop_sz : Nat.size (gc % 16) ≤ 5 :=
    le_trans (Nat.size_le_size (Nat.le_of_lt (Nat.mod_lt _ (by decide)))) (by decide)
  have h16 : Nat.size 16 = 5 := by decide
  have hvals1 : (vals ++ [evalPureOp (gc % 16) a b]).length = vals.length + 1 := by simp
  have hif1 := ebIfBit 1 2 (18 * B) f4 a rfl (by decide) (by omega)
  have hif2 := ebIfBit 0 1 (18 * B) f4 b rfl (by decide) (by omega)
  have hbit_op := ebWkT (ebMod (ebVar 3 f4 (.nat gc)) (evalBound_cNat 16 f4) (S := 24 * B)) (t' := 2 * B) (by vsω)
  have hif1v : Nat.size (if a then 2 else 0) ≤ 2 := by cases a <;> decide
  have hbitv : Nat.size ((if a then 2 else 0) + (if b then 1 else 0)) ≤ 2 := by cases a <;> cases b <;> decide
  have hbit_idx := ebWkT (ebAdd hif1 hif2 (S := 24 * B)) (t' := 2 * B) (by vsω)
  have hbit := ebWkT (ebTestBit hbit_op hbit_idx (S := 30 * B)) (t' := 5 * B) (by omega)
  have hev_op : (gc % 16).testBit ((if a then 2 else 0) + (if b then 1 else 0)) = evalPureOp (gc % 16) a b := by
    cases a <;> cases b <;> simp [evalPureOp]
  rw [hev_op] at hbit
  have hp1_f := ebWkT (ebFst (ebVar 4 f4 (.pair (.nat rem) (.word vals))) (S := 24 * B)) (t' := 4 * B) (by vsω)
  have hvar6 : f4.getD 6 (.nat 0) = .nat R := by simpa [f4, List.getD] using h6
  have hp1 := ebWkT (ebDiv hp1_f (ebVar 6 f4 (.nat R) hvar6) (S := 30 * B)) (t' := 9 * B) (by vsω)
  have hp2_w := ebWkT (ebSnd (ebVar 4 f4 (.pair (.nat rem) (.word vals))) (S := 24 * B)) (t' := 4 * B) (by vsω)
  have hp2 := ebWkT (ebSnocBit hp2_w hbit (S := 38 * B) (by omega) (by vsω)
      (by dsimp only [valSize]; rw [hvals1]; omega))
    (t' := 11 * B) (by dsimp only [valSize]; rw [hvals1]; omega)
  exact ebWkT (ebPairS hp1 hp2 (S := 60 * B) (by omega) (by vsω) (by dsimp only [valSize]; rw [hvals1]; omega))
    (by dsimp only [valSize]; rw [hvals1]; omega)

private theorem evalCircuitCodeBodyProg_evalBound_aux (n s code idx W R B : Nat) (z : Word)
    (st : Nat × Word) (hlt : idx < s) (hst1 : st.1 ≤ code) (hst2 : st.2.length = z.length + idx)
    (hW : W = n + s) (hR : R = 16 * W * W) (hB : B = Nat.size code + n + s + z.length + 20) :
    EvalBound evalCircuitCodeBodyProg
      (.pair (.nat st.1) (.word st.2) :: .nat idx ::
        [.nat R, .nat W, .pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))])
      (.pair (.nat (evalCircuitCodeStep W st).1) (.word (evalCircuitCodeStep W st).2))
      (55 * B) (60 * B) := by
  let e2 : List Val := [.nat R, .nat W, .pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))]
  have h16 : Nat.size 16 = 5 := rfl
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hs_sz : Nat.size s ≤ s := nat_size_le_self s
  have hW_sz : Nat.size W ≤ W := nat_size_le_self W
  have h16W_sz : Nat.size (16 * W) ≤ W + 5 := by have := nat_size_mul_le 16 W; omega
  have hR_sz : Nat.size R ≤ 2 * W + 5 := hR ▸ le_trans (nat_size_mul_le (16 * W) W) (by omega)
  have hrem_sz : Nat.size st.1 ≤ Nat.size code := Nat.size_le_size hst1
  have hrem_B : Nat.size st.1 ≤ B := le_trans hrem_sz (by rw [hB]; omega)
  have hgc_B : Nat.size (st.1 % R) ≤ B := le_trans (Nat.size_le_size (Nat.mod_le _ _)) hrem_B
  have hq_B : Nat.size (st.1 % R / 16) ≤ B := le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hgc_B
  have hdiv_B : Nat.size (st.1 / R) ≤ B := le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hrem_B
  have hqm_B : Nat.size (st.1 % R / 16 % W) ≤ B := le_trans (Nat.size_le_size (Nat.mod_le _ W)) hq_B
  have hqd_B : Nat.size (st.1 % R / 16 / W) ≤ B := le_trans (Nat.size_le_size (Nat.div_le_self _ W)) hq_B
  have hidx_B : Nat.size idx ≤ B := le_trans (nat_size_le_self idx) (by omega)
  have hvals_len : st.2.length ≤ B := by rw [hst2, hB]; omega
  have hst_sz : valSize (.pair (.nat st.1) (.word st.2)) ≤ B := by dsimp only [valSize]; rw [hB, hst2]; omega
  have he2_sz : envSize e2 ≤ 6 * B := by dsimp only [e2, envSize, valSize]; rw [hW, hB] at *; omega
  let f0 : List Val := .pair (.nat st.1) (.word st.2) :: .nat idx :: e2
  have hf0_sz : envSize f0 ≤ 9 * B := by dsimp only [f0, envSize, valSize]; omega
  have hgc_fst := ebWkT (ebFst (ebVar 0 f0 (.pair (.nat st.1) (.word st.2))) (S := 14 * B)) (t' := 5 * B) (by vsω)
  have hgc := ebWkT (ebMod hgc_fst (ebVar 2 f0 (.nat R)) (S := 60 * B)) (t' := 9 * B) (by vsω)
  let f1 : List Val := .nat (st.1 % R) :: f0
  have hf1_sz : envSize f1 ≤ 11 * B := by dsimp only [f1, envSize, valSize]; omega
  have hq := ebWkT (ebDiv (ebVar 0 f1 (.nat (st.1 % R))) (evalBound_cNat 16 f1) (S := 60 * B)) (t' := 3 * B) (by vsω)
  let f2 : List Val := .nat (st.1 % R / 16) :: f1
  have hf2_sz : envSize f2 ≤ 13 * B := by dsimp only [f2, envSize, valSize]; omega
  have ha_idx := ebWkT (ebMod (ebVar 0 f2 (.nat (st.1 % R / 16))) (ebVar 5 f2 (.nat W)) (S := 20 * B))
    (t' := 4 * B) (by vsω)
  have ha_w := ebWkT (ebSnd (ebVar 2 f2 (.pair (.nat st.1) (.word st.2))) (S := 20 * B)) (t' := 4 * B) (by vsω)
  have ha := ebWkT (ebGetBit ha_w ha_idx (S := 60 * B)) (t' := 9 * B) (by vsω)
  let f3 : List Val := .bool (st.2.getD (st.1 % R / 16 % W) false) :: f2
  have hf3_sz : envSize f3 ≤ 14 * B := by dsimp only [f3, envSize, valSize]; omega
  have hb_idx := ebWkT (ebDiv (ebVar 1 f3 (.nat (st.1 % R / 16))) (ebVar 6 f3 (.nat W)) (S := 22 * B))
    (t' := 4 * B) (by vsω)
  have hb_w := ebWkT (ebSnd (ebVar 3 f3 (.pair (.nat st.1) (.word st.2))) (S := 22 * B)) (t' := 4 * B) (by vsω)
  have hb := ebWkT (ebGetBit hb_w hb_idx (S := 60 * B)) (t' := 9 * B) (by vsω)
  have hf4_sz : envSize (.bool (st.2.getD (st.1 % R / 16 / W) false) :: f3) ≤ 15 * B := by
    dsimp only [envSize, valSize]; omega
  have hpair := evalCircuitCodePairProg_evalBound B R (st.1 % R) (st.1 % R / 16) st.1 st.2
    (st.2.getD (st.1 % R / 16 % W) false) (st.2.getD (st.1 % R / 16 / W) false)
    (.nat idx :: e2) hrem_B (by omega) hgc_B hdiv_B (by omega) hf4_sz rfl (by omega)
  dsimp only [evalCircuitCodeStep]; rw [← hR]
  exact ebWkT (ebLetS hgc (ebLetS hq (ebLetS ha (ebLetS hb hpair)))) (by omega)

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
  exact evalCircuitCodeBodyProg_evalBound_aux n s code idx W R B z st hlt hst1 hst2 rfl rfl rfl

private theorem evalCircuitCodeTailProg_evalBound_aux (n s code outCode W R B : Nat) (z vals : Word)
    (hfin1 : outCode ≤ code) (hfin2 : vals.length = z.length + s)
    (hW : W = n + s) (hR : R = 16 * W * W) (hB : B = Nat.size code + n + s + z.length + 20) :
    EvalBound evalCircuitCodeTailProg
      (.pair (.nat outCode) (.word vals) ::
        [.nat R, .nat W, .pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))])
      (.bool ((decodePureOut outCode).eval vals)) (36 * B) (60 * B) := by
  let e2 : List Val := [.nat R, .nat W, .pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))]
  have h0 : Nat.size 0 = 0 := rfl
  have h1 : Nat.size 1 = 1 := rfl
  have h2 : Nat.size 2 = 2 := rfl
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hs_sz : Nat.size s ≤ s := nat_size_le_self s
  have hW_sz : Nat.size W ≤ W := nat_size_le_self W
  have h16W_sz : Nat.size (16 * W) ≤ W + 5 := by
    have h16 : Nat.size 16 ≤ 5 := by decide
    have := nat_size_mul_le 16 W; omega
  have hR_sz : Nat.size R ≤ 2 * W + 5 := hR ▸ le_trans (nat_size_mul_le (16 * W) W) (by omega)
  have hout_sz : Nat.size outCode ≤ Nat.size code := Nat.size_le_size hfin1
  have hout_B : Nat.size outCode ≤ B := le_trans hout_sz (by rw [hB]; omega)
  have hsub_B : Nat.size (outCode - 2) ≤ B := le_trans (Nat.size_le_size (Nat.sub_le _ _)) hout_B
  have hdiv2_B : Nat.size ((outCode - 2) / 2) ≤ B := le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hsub_B
  have hmod2_B : Nat.size ((outCode - 2) % 2) ≤ 2 :=
    le_trans (Nat.size_le_size (Nat.le_of_lt (Nat.mod_lt _ (by decide)))) (by decide)
  have hvals_len : vals.length ≤ B := by rw [hfin2, hB]; omega
  have hfin_sz : valSize (.pair (.nat outCode) (.word vals)) ≤ B := by dsimp only [valSize]; rw [hB, hfin2]; omega
  have he2_sz : envSize e2 ≤ 6 * B := by dsimp only [e2, envSize, valSize]; rw [hW, hB] at *; omega
  let e3 : List Val := .pair (.nat outCode) (.word vals) :: e2
  have he3_sz : envSize e3 ≤ 7 * B := by dsimp only [e3, envSize, valSize]; omega
  have hout_var := ebWkT (ebFst (ebVar 0 e3 (.pair (.nat outCode) (.word vals))) (S := 60 * B)) (t' := 4 * B) (by vsω)
  let e4 : List Val := .nat outCode :: e3
  have he4_sz : envSize e4 ≤ 8 * B := by dsimp only [e4, envSize, valSize]; omega
  let tailElse := WordProg.ifThenElse (.binOp .eqVal (.var 0) (.cNat 1)) (.cBool true)
    (.binOp .xorB (.binOp .getBit (.unOp .sndOp (.var 1)) (.binOp .divN (.binOp .subN (.var 0) (.cNat 2)) (.cNat 2)))
      (.binOp .eqVal (.binOp .modN (.binOp .subN (.var 0) (.cNat 2)) (.cNat 2)) (.cNat 1)))
  have htail : EvalBound (.ifThenElse (.binOp .eqVal (.var 0) (.cNat 0)) (.cBool false) tailElse)
      e4 (.bool ((decodePureOut outCode).eval vals)) (30 * B) (60 * B) := by
    have hc0 := ebWkT (ebEqVal (ebVar 0 e4 (.nat outCode)) (evalBound_cNat 0 e4) (S := 60 * B)) (t' := 2 * B) (by vsω)
    by_cases h0c : outCode = 0
    · have ht := ebIfTrueS (e := tailElse) (S := 60 * B) hc0
        (by simp [h0c, Val.asBool]) (ebWkS (evalBound_cBool false e4) (by omega))
      simp [decodePureOut, h0c, PureOut.eval]; exact ebWkT ht (by omega)
    · have hc1 := ebWkT (ebEqVal (ebVar 0 e4 (.nat outCode)) (evalBound_cNat 1 e4) (S := 60 * B)) (t' := 2 * B) (by vsω)
      by_cases h1c : outCode = 1
      · have hinner := ebIfTrueS (e := .binOp .xorB (.binOp .getBit (.unOp .sndOp (.var 1))
              (.binOp .divN (.binOp .subN (.var 0) (.cNat 2)) (.cNat 2)))
            (.binOp .eqVal (.binOp .modN (.binOp .subN (.var 0) (.cNat 2)) (.cNat 2)) (.cNat 1))) (S := 60 * B)
          hc1 (by simp [h1c, Val.asBool]) (ebWkS (evalBound_cBool true e4) (by omega))
        have ht := ebIfFalseS (t := .cBool false) (S := 60 * B) hc0 (by simp [h0c, Val.asBool]) hinner
        simp [decodePureOut, h1c, PureOut.eval]; exact ebWkT ht (by omega)
      · have hsub := ebWkT (ebSub (ebVar 0 e4 (.nat outCode)) (evalBound_cNat 2 e4) (S := 16 * B))
          (t' := 3 * B) (by vsω)
        have hdiv := ebWkT (ebDiv hsub (evalBound_cNat 2 e4) (S := 20 * B)) (t' := 5 * B) (by vsω)
        have hwire_w := ebWkT (ebSnd (ebVar 1 e4 (.pair (.nat outCode) (.word vals))) (S := 20 * B))
          (t' := 4 * B) (by vsω)
        have hwire := ebWkT (ebGetBit hwire_w hdiv (S := 60 * B)) (t' := 10 * B) (by vsω)
        have hmod := ebWkT (ebMod hsub (evalBound_cNat 2 e4) (S := 20 * B)) (t' := 4 * B) (by vsω)
        have hneg := ebWkT (ebEqVal hmod (evalBound_cNat 1 e4) (S := 24 * B)) (t' := 6 * B) (by vsω)
        have hxor := ebXorB hwire hneg (S := 60 * B)
        have hinner := ebIfFalseS (t := .cBool true) (S := 60 * B) hc1 (by simp [h1c, Val.asBool]) hxor
        have ht := ebIfFalseS (t := .cBool false) (S := 60 * B) hc0 (by simp [h0c, Val.asBool]) hinner
        have hev : (decodePureOut outCode).eval vals =
            xor (vals.getD ((outCode - 2) / 2) false) (decide ((outCode - 2) % 2 = 1)) := by
          simp [decodePureOut, h0c, h1c, PureOut.eval]
        rw [hev]
        have hdec_eq : decide (Val.nat ((outCode - 2) % 2) = Val.nat 1) = decide ((outCode - 2) % 2 = 1) := by simp
        rw [hdec_eq] at ht; exact ebWkT ht (by omega)
  exact ebWkT (ebLetS hout_var htail) (by omega)

private theorem evalCircuitCodeTailProg_evalBound (n s code outCode : Nat) (z vals : Word)
    (hfin1 : outCode ≤ code) (hfin2 : vals.length = z.length + s) :
    let W := n + s
    let R := 16 * W * W
    let B := Nat.size code + n + s + z.length + 20
    let e2 : List Val := [.nat R, .nat W, .pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))]
    EvalBound evalCircuitCodeTailProg (.pair (.nat outCode) (.word vals) :: e2)
      (.bool ((decodePureOut outCode).eval vals)) (36 * B) (60 * B) := by
  intro W R B e2
  exact evalCircuitCodeTailProg_evalBound_aux n s code outCode W R B z vals hfin1 hfin2 rfl rfl rfl

private theorem evalCircuitCodeProg_evalBound_aux (n s code B W R : Nat) (z : Word)
    (hB : B = Nat.size code + n + s + z.length + 20) (hW : W = n + s) (hR : R = 16 * W * W) :
    EvalBound evalCircuitCodeProg [.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))]
      (.bool (evalCircuitCode n s code z)) ((s + 2) * (60 * B)) (60 * B) := by
  let arg := Val.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))
  have h16 : Nat.size 16 = 5 := rfl
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hs_sz : Nat.size s ≤ s := nat_size_le_self s
  have hW_sz : Nat.size W ≤ W := nat_size_le_self W
  have h16W_sz : Nat.size (16 * W) ≤ W + 5 := by have := nat_size_mul_le 16 W; omega
  have hR_sz : Nat.size R ≤ 2 * W + 5 := hR ▸ le_trans (nat_size_mul_le (16 * W) W) (by omega)
  let e0 : List Val := [arg]
  have harg_sz : valSize arg ≤ B := by dsimp only [arg, valSize]; omega
  have he0_sz : envSize e0 ≤ B := by dsimp only [e0, envSize]; omega
  have hf_p := ebFst (ebVar 0 e0 arg) (S := 4 * B) (by omega) (by dsimp only [arg] at *; vsω)
  have hw_eb := ebWkT (ebAdd (ebFst hf_p (S := 4 * B) (by omega) (by vsω)) (ebSnd hf_p (S := 4 * B) (by omega) (by vsω))
    (S := 60 * B) (by omega) (by vsω) (by rw [← hW]; vsω)) (t' := 15 * B) (by rw [← hW]; vsω)
  let e1 : List Val := .nat W :: e0
  have he1_sz : envSize e1 ≤ 3 * B := by dsimp only [e1, envSize, valSize]; omega
  have h16w := ebMul (evalBound_cNat 16 e1) (ebVar 0 e1 (.nat W)) (S := 8 * B)
  have hr_eb := ebWkT (ebMul h16w (ebVar 0 e1 (.nat W)) (S := 60 * B) (by omega) (by vsω) (by rw [← hR]; vsω))
    (t' := 15 * B) (by rw [← hR]; vsω)
  let e2 : List Val := .nat R :: e1
  have he2_sz : envSize e2 ≤ 6 * B := by dsimp only [e2, envSize, valSize]; omega
  let Inv : Nat → Val → Prop := fun idx acc =>
    let st := evalCircuitCodeLoop W idx code z; acc = .pair (.nat st.1) (.word st.2)
  have hbf := ebFst (ebVar 2 e2 arg) (S := 10 * B) (by omega) (by dsimp only [arg] at *; vsω)
  have hloop := ebForLoopS (T_step := 60 * B) (S_step := 60 * B) Inv
    (ebSnd hbf (S := 10 * B) (by omega) (by vsω))
    (ebSnd (ebVar 2 e2 arg) (S := 10 * B) (by omega) (by dsimp only [arg] at *; vsω)) rfl
    (by omega) (by omega)
    (fun idx acc hlt hacc => by
      dsimp only [Inv] at hacc; subst hacc
      obtain ⟨hst1, hst2⟩ := evalCircuitCodeLoop_bounds W idx code z
      have hidx_sz : Nat.size idx ≤ idx := nat_size_le_self idx
      have hev_b := evalCircuitCodeBodyProg_evalBound n s code idx z _ hlt hst1 hst2
      dsimp only at hev_b; rw [← hW] at hev_b; rw [← hR, ← hB] at hev_b
      rw [← evalCircuitCodeLoop_succ_right] at hev_b
      exact ⟨_, _, hev_b, by dsimp only [Inv], by vsω⟩)
  obtain ⟨vf, hvf, hloop_eb⟩ := hloop
  dsimp only [Inv] at hvf; subst hvf
  obtain ⟨hfin1, hfin2⟩ := evalCircuitCodeLoop_bounds W s code z
  have htail := evalCircuitCodeTailProg_evalBound n s code
    (evalCircuitCodeLoop W s code z).1 z (evalCircuitCodeLoop W s code z).2 hfin1 hfin2
  dsimp only at htail; rw [← hW] at htail; rw [← hR, ← hB] at htail
  have hfull := ebLetS (hW ▸ hw_eb) (ebLetS (hR ▸ hr_eb) (ebLetS hloop_eb htail))
  have hev : (decodePureOut (evalCircuitCodeLoop W s code z).1).eval (evalCircuitCodeLoop W s code z).2 =
      evalCircuitCode n s code z := by dsimp only [evalCircuitCode]; rw [← hW]
  rw [hev] at hfull
  refine evalBound_weaken hfull ?_ (Nat.le_refl _)
  have hm : (s + 2) * (60 * B) = 120 * B + s * (60 * B) := by rw [Nat.add_mul, Nat.add_comm, ← Nat.mul_assoc]
  rw [hm]; vsω

/-- `EvalBound` specification of `evalCircuitCodeProg`. -/
theorem evalCircuitCodeProg_evalBound (n s code : Nat) (z : Word) :
    EvalBound evalCircuitCodeProg [.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word z))]
      (.bool (evalCircuitCode n s code z))
      ((s + 2) * (60 * (Nat.size code + n + s + z.length + 20)))
      (60 * (Nat.size code + n + s + z.length + 20)) :=
  evalCircuitCodeProg_evalBound_aux n s code _ _ _ z rfl rfl rfl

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

private theorem matchesPrefixProg_evalBound_aux (n s code B : Nat) (u : Prefix)
    (hu : u.length ≤ 2 ^ n) (hB : B = Nat.size code + n + s + u.length + 20) :
    EvalBound matchesPrefixProg [.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word u))]
      (.bool (matchesPrefix n s code u)) ((u.length + 1) * ((s + 2) * (160 * B))) (160 * B) := by
  let arg := Val.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word u))
  have h1 : Nat.size 1 = 1 := rfl
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hs_sz : Nat.size s ≤ s := nat_size_le_self s
  have hu_sz : Nat.size u.length ≤ u.length := nat_size_le_self u.length
  have hst_sz : Nat.size (sliceStart n) ≤ n + 1 := by
    have : sliceStart n < 2 ^ (n + 1) := by
      unfold sliceStart; have := @Nat.one_le_two_pow n; rw [Nat.pow_succ, Nat.mul_two]; omega
    exact nat_size_le_of_lt_two_pow this
  have hst_eq : 2 ^ n - 1 = sliceStart n := rfl
  have hpow2_sz : Nat.size (2 ^ n) = n + 1 := nat_size_pow2 n
  have harg_sz : valSize arg ≤ B := by dsimp only [arg, valSize]; omega
  let e0 : List Val := [arg]
  have he0_sz : envSize e0 ≤ B := by dsimp only [e0, envSize]; omega
  have hf_p := ebFst (ebVar 0 e0 arg) (S := 6 * B) (by omega) (by vsω)
  have hpow := ebPow2 (ebFst hf_p (S := 6 * B)) (S := 8 * B)
  have hst_raw := ebSub hpow (evalBound_cNat 1 e0) (S := 160 * B) (by omega) (by vsω) (by rw [hst_eq]; vsω)
  have hst : EvalBound (.binOp .subN (.unOp .pow2Nat (.unOp .fstOp (.unOp .fstOp (.var 0)))) (.cNat 1))
      e0 (.nat (sliceStart n)) (12 * B) (160 * B) :=
    hst_eq ▸ ebWkT hst_raw (t' := 12 * B) (by rw [hst_eq]; vsω)
  let e1 : List Val := .nat (sliceStart n) :: e0
  have he1_sz : envSize e1 ≤ 2 * B := by dsimp only [e1, envSize, valSize]; omega
  have hs_p := ebSnd (ebVar 1 e1 arg) (S := 8 * B) (by omega) (by vsω)
  have hbound := ebWordLen (ebSnd hs_p (S := 8 * B)) (S := 10 * B)
  let Inv : Nat → Val → Prop := fun idx acc => acc = .bool (matchesPrefix n s code (u.take idx))
  have hloop := ebForLoopS (T_step := (s + 2) * (160 * B)) (S_step := 160 * B)
    Inv hbound (ebWkS (evalBound_cBool true e1) (s' := 160 * B) (by omega)) (by simp [Inv]) (by vsω) (by vsω)
    (fun idx acc hlt hacc => by
      dsimp only [Inv] at hacc; subst hacc
      have hidx_lt : idx < 2 ^ n := lt_of_lt_of_le hlt hu
      have hidx_sz : Nat.size idx ≤ u.length := le_trans (nat_size_le_self idx) (Nat.le_of_lt hlt)
      have hw_len : (natToWord (sliceStart n + idx)).length = n := natToWord_sliceStart_add_length n idx hidx_lt
      have hsum_sz : Nat.size (sliceStart n + idx) ≤ n + 1 := by
        have := sliceStart_add_two_pow n; unfold sliceEnd at this; exact nat_size_le_of_lt_two_pow (by omega)
      let f0 : List Val := .bool (matchesPrefix n s code (u.take idx)) :: .nat idx :: e1
      have hf0_sz : envSize f0 ≤ 4 * B := by dsimp only [f0, envSize, valSize]; omega
      have hsum := ebAdd (ebVar 2 f0 (.nat (sliceStart n))) (ebVar 1 f0 (.nat idx)) (S := 12 * B)
      have hword := ebNatToWord hsum (S := 14 * B) (by omega) (by dsimp only [valSize]; rw [hw_len]; omega)
      have hf_snd := ebSnd (ebVar 3 f0 arg) (S := 12 * B) (by omega) (by vsω)
      have harg2 := ebPairS (ebFst hf_snd (S := 12 * B)) hword (S := 20 * B)
        (by omega) (by vsω) (by dsimp only [valSize]; rw [hw_len]; omega)
      have hf_ns := ebFst (ebVar 3 f0 arg) (S := 12 * B) (by omega) (by vsω)
      have harg := ebWkT (ebPairS hf_ns harg2 (S := 28 * B) (by omega) (by vsω)
        (by dsimp only [valSize]; rw [hw_len]; omega)) (t' := 26 * B) (by dsimp only [valSize]; rw [hw_len]; omega)
      have hB_le : Nat.size code + n + s + (natToWord (sliceStart n + idx)).length + 20 ≤ 2 * B := by
        rw [hw_len, hB]; omega
      have h60_le : 60 * (Nat.size code + n + s + (natToWord (sliceStart n + idx)).length + 20) ≤ 120 * B := by
        have := Nat.mul_le_mul_left 60 hB_le; rwa [← Nat.mul_assoc] at this
      have hcall : EvalBound (.call1 evalCircuitCodeProg (.mkPair (.unOp .fstOp (.var 3))
            (.mkPair (.unOp .fstOp (.unOp .sndOp (.var 3))) (.unOp .natToWordOp (.binOp .addN (.var 2) (.var 1)))))) f0
          (.bool (evalCircuitCode n s code (natToWord (sliceStart n + idx))))
          (26 * B + (s + 2) * (120 * B) + 1) (126 * B) :=
        ebWkT (ebCallS harg (evalCircuitCodeProg_evalBound n s code (natToWord (sliceStart n + idx))) (S := 126 * B)
          (by omega) (le_trans (Nat.add_le_add hf0_sz h60_le) (by omega)))
          (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (s + 2) h60_le) (26 * B)) 1)
      have hget := ebGetBit (ebSnd hf_snd (S := 12 * B)) (ebVar 1 f0 (.nat idx)) (S := 14 * B)
      have heqv := ebEqVal hcall hget (S := 128 * B)
      have hbody := ebAndB (ebVar 0 f0 (.bool (matchesPrefix n s code (u.take idx)))) heqv (S := 160 * B)
      refine ⟨_, _, hbody, ?_, ?_⟩
      · dsimp only [Inv]
        have htake : u.take (idx + 1) = u.take idx ++ [u.getD idx false] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt]; simp [List.getD_eq_getElem?_getD, hlt]
        rw [htake, matchesPrefix_append_singleton, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
        congr 1; congr 1
        cases evalCircuitCode n s code (natToWord (sliceStart n + idx)) <;> cases u.getD idx false <;> decide
      · have hsplit : (s + 2) * (160 * B) = (s + 2) * (120 * B) + (s + 2) * (40 * B) := by
          rw [← Nat.mul_add]; exact congrArg ((s + 2) * ·) (by rw [← Nat.add_mul])
        have h80 : 80 * B ≤ (s + 2) * (40 * B) := by
          have h40 : 2 * (40 * B) = 80 * B := by ac_rfl
          rw [← h40]; exact Nat.mul_le_mul_right (40 * B) (Nat.le_add_left 2 s)
        rw [hsplit]; vsω)
  obtain ⟨vf, hvf, hloop_eb⟩ := hloop
  dsimp only [Inv] at hvf; rw [List.take_length] at hvf; subst hvf
  refine evalBound_weaken (ebLetS hst hloop_eb) ?_ (Nat.le_refl _)
  have hmul : (u.length + 1) * ((s + 2) * (160 * B)) = (s + 2) * (160 * B) + u.length * ((s + 2) * (160 * B)) := by
    rw [Nat.succ_mul, Nat.add_comm]
  have hge : 320 * B ≤ (s + 2) * (160 * B) := by
    have h160 : 2 * (160 * B) = 320 * B := by ac_rfl
    rw [← h160]; exact Nat.mul_le_mul_right (160 * B) (Nat.le_add_left 2 s)
  rw [hmul]; vsω

/-- `EvalBound` specification of `matchesPrefixProg` when `u.length ≤ 2 ^ n`. -/
theorem matchesPrefixProg_evalBound (n s code : Nat) (u : Prefix) (hu : u.length ≤ 2 ^ n) :
    EvalBound matchesPrefixProg [.pair (.pair (.nat n) (.nat s)) (.pair (.nat code) (.word u))]
      (.bool (matchesPrefix n s code u))
      ((u.length + 1) * ((s + 2) * (160 * (Nat.size code + n + s + u.length + 20))))
      (160 * (Nat.size code + n + s + u.length + 20)) :=
  matchesPrefixProg_evalBound_aux n s code _ u hu rfl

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

private theorem circuitCodeBound_sz_bound (n s : Nat) :
    s * (2 * Nat.size (n + s) + 6) ≤ 8 * (Nat.size (circuitCodeBound n s) + n + s + 10) := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hns1 : 1 ≤ n + s := by omega
    have hsp : 1 ≤ Nat.size (n + s) := Nat.size_pos.mpr hns1
    have hlb : 2 ^ (Nat.size (n + s) - 1) ≤ n + s := two_pow_size_sub_one_le hns1
    have h16 : 2 ^ (2 * Nat.size (n + s) + 2) ≤ 16 * (n + s) * (n + s) := by
      have heq : 2 * Nat.size (n + s) + 2 = 4 + (Nat.size (n + s) - 1) + (Nat.size (n + s) - 1) := by omega
      rw [heq, Nat.pow_add, Nat.pow_add]
      calc (2 ^ 4 * 2 ^ (Nat.size (n + s) - 1)) * 2 ^ (Nat.size (n + s) - 1)
          = 16 * (2 ^ (Nat.size (n + s) - 1) * 2 ^ (Nat.size (n + s) - 1)) := by ac_rfl
        _ ≤ 16 * ((n + s) * (n + s)) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul hlb hlb)
        _ = 16 * (n + s) * (n + s) := (Nat.mul_assoc 16 (n + s) (n + s)).symm
    have hM_ge : 2 ^ (s * (2 * Nat.size (n + s) + 2)) ≤ circuitCodeBound n s := by
      dsimp only [circuitCodeBound, gateRadix]
      rw [Nat.mul_comm s, Nat.pow_mul]
      exact le_trans (Nat.pow_le_pow_left h16 s) (Nat.le_mul_of_pos_left _ (by omega))
    have hexp : s * (2 * Nat.size (n + s) + 2) < Nat.size (circuitCodeBound n s) :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt hM_ge (Nat.lt_size_self _))
    have hsplit : s * (2 * Nat.size (n + s) + 6) = s * (2 * Nat.size (n + s) + 2) + 4 * s := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm 4 s]; omega
    omega

private theorem sliceMatchCountProg_evalBound_aux (n s M B : Nat) (u : Prefix)
    (hu : u.length ≤ 2 ^ n) (hM_eq : circuitCodeBound n s = M)
    (hB : Nat.size M + n + s + u.length + 30 = B) :
    EvalBound sliceMatchCountProg [.pair (.pair (.nat n) (.nat s)) (.word u)]
      (.nat (sliceMatchCount n s u)) ((M + 2) * ((u.length + 1) * ((s + 2) * (360 * B)))) (360 * B) := by
  let arg := Val.pair (.pair (.nat n) (.nat s)) (.word u)
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hs_sz : Nat.size s ≤ s := nat_size_le_self s
  have harg_sz : valSize arg ≤ B := by dsimp only [arg, valSize]; omega
  have hvp : valSize (.pair (.nat n) (.nat s)) ≤ B := by vsω
  have hvu : valSize (.word u) ≤ B := by vsω
  have h0_sz : Nat.size 0 = 0 := rfl
  let e0 : List Val := [arg]
  have he0_sz : envSize e0 ≤ B := by dsimp only [e0, envSize]; omega
  have hcb_arg := ebWkT (ebFst (ebVar 0 e0 arg) (S := 4 * B) (by omega) (by omega)) (t' := 4 * B) (by vsω)
  have hcb_sz := circuitCodeBound_sz_bound n s
  rw [hM_eq] at hcb_sz
  have h32_W : 32 * (s * (2 * Nat.size (n + s) + 6) + Nat.size n + Nat.size s + 20) ≤ 290 * B := by omega
  have hcb_spec := circuitCodeBoundProg_evalBound n s
  rw [hM_eq] at hcb_spec
  have hcb : EvalBound (.call1 circuitCodeBoundProg (.unOp .fstOp (.var 0))) e0 (.nat M)
      (4 * B + (s + 2) * (340 * B)) (360 * B) := by
    refine ebWkT (ebCallS hcb_arg hcb_spec (S := 360 * B) (by omega)
      (le_trans (Nat.add_le_add he0_sz h32_W) (by omega))) ?_
    have h50 : 1 ≤ (s + 2) * (50 * B) := le_trans (by omega : 1 ≤ 50 * B) (Nat.le_mul_of_pos_left _ (by omega))
    have hsplit : (s + 2) * (340 * B) = (s + 2) * (290 * B) + (s + 2) * (50 * B) := by
      rw [← Nat.mul_add]; exact congrArg ((s + 2) * ·) (by rw [← Nat.add_mul])
    have hmul := Nat.mul_le_mul_left (s + 2) h32_W
    rw [hsplit]; omega
  let e1 : List Val := .nat M :: e0
  have he1_sz : envSize e1 ≤ 2 * B := by dsimp only [e1, envSize, valSize]; omega
  let Inv : Nat → Val → Prop := fun idx acc =>
    acc = .nat (((List.range idx).filter fun code => matchesPrefix n s code u).length)
  have hloop := ebForLoopS (T_step := (u.length + 1) * ((s + 2) * (360 * B)))
    (S_step := 360 * B) Inv (ebVar 0 e1 (.nat M)) (evalBound_cNat 0 e1) (by simp [Inv])
    (by vsω) (by vsω)
    (fun idx acc hlt hacc => by
      dsimp only [Inv] at hacc; subst hacc
      generalize hcnt_eq : ((List.range idx).filter fun code => matchesPrefix n s code u).length = cnt
      have hcnt_le : cnt ≤ M := by
        rw [← hcnt_eq]
        have := List.length_filter_le (fun code => matchesPrefix n s code u) (List.range idx)
        rw [List.length_range] at this; omega
      have hidx_sz : Nat.size idx ≤ Nat.size M := Nat.size_le_size (Nat.le_of_lt hlt)
      have hcnt_sz : Nat.size cnt ≤ Nat.size M := Nat.size_le_size hcnt_le
      have h1_sz : Nat.size 1 = 1 := rfl
      have hcnt1_sz : Nat.size (cnt + 1) ≤ Nat.size M + 2 := by have := nat_size_add_le cnt 1; omega
      let f0 : List Val := .nat cnt :: .nat idx :: e1
      have hf0_sz : envSize f0 ≤ 4 * B := by dsimp only [f0, envSize, valSize]; omega
      have hf_u := ebSnd (ebVar 3 f0 arg) (S := 6 * B) (by omega) (by omega)
      have harg2 := ebPairS (ebVar 1 f0 (.nat idx)) hf_u (S := 14 * B)
      have hf_ns := ebFst (ebVar 3 f0 arg) (S := 6 * B) (by omega) (by omega)
      have harg := ebPairS hf_ns harg2 (S := 20 * B)
      have h160 : 160 * (Nat.size idx + n + s + u.length + 20) ≤ 160 * B := Nat.mul_le_mul_left 160 (by omega)
      have hTsub := Nat.mul_le_mul_left (u.length + 1) (Nat.mul_le_mul_left (s + 2) h160)
      have hcall := ebCallS harg (matchesPrefixProg_evalBound n s idx u hu) (S := 360 * B)
        (by omega) (le_trans (Nat.add_le_add hf0_sz h160) (by omega))
      have h200 : 200 * B ≤ (u.length + 1) * ((s + 2) * (200 * B)) :=
        le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
      have h360 : (u.length + 1) * ((s + 2) * (360 * B)) =
          (u.length + 1) * ((s + 2) * (160 * B)) + (u.length + 1) * ((s + 2) * (200 * B)) := by
        rw [← Nat.mul_add]; refine congrArg ((u.length + 1) * ·) ?_
        rw [← Nat.mul_add]; exact congrArg ((s + 2) * ·) (by rw [← Nat.add_mul])
      cases hm : matchesPrefix n s idx u with
      | true =>
          have hadd := ebAdd (ebVar 0 f0 (.nat cnt)) (evalBound_cNat 1 f0) (S := 360 * B)
          refine ⟨_, _, ebIfTrueS (e := .var 0) (S := 360 * B) hcall (by simp [Val.asBool, hm]) hadd, ?_, ?_⟩
          · simp [Inv, List.range_succ, List.filter_append, hm, hcnt_eq]
          · rw [h360]; vsω
      | false =>
          have hv0 := ebWkS (ebVar 0 f0 (.nat cnt)) (s' := 360 * B) (by vsω)
          refine ⟨_, _, ebIfFalseS (t := .binOp .addN (.var 0) (.cNat 1)) (S := 360 * B)
            hcall (by simp [Val.asBool, hm]) hv0, ?_, ?_⟩
          · simp [Inv, List.range_succ, List.filter_append, hm, hcnt_eq]
          · rw [h360]; vsω)
  obtain ⟨vf, hvf, hloop_eb⟩ := hloop
  dsimp only [Inv] at hvf; subst hvf
  have hmc : sliceMatchCount n s u = ((List.range M).filter fun code => matchesPrefix n s code u).length := by
    unfold sliceMatchCount; rw [hM_eq]
  rw [hmc]
  refine ebWkT (ebLetS hcb hloop_eb) ?_
  have hcb_T : (s + 2) * (340 * B) + 20 * B ≤ (s + 2) * (360 * B) := by
    have hs360 : (s + 2) * (360 * B) = (s + 2) * (340 * B) + (s + 2) * (20 * B) := by
      rw [← Nat.mul_add]; exact congrArg ((s + 2) * ·) (by rw [← Nat.add_mul])
    have := Nat.le_mul_of_pos_left (20 * B) (by omega : 0 < s + 2)
    omega
  have hmul : (M + 2) * ((u.length + 1) * ((s + 2) * (360 * B))) =
      2 * ((u.length + 1) * ((s + 2) * (360 * B))) + M * ((u.length + 1) * ((s + 2) * (360 * B))) := by
    rw [Nat.add_mul, Nat.add_comm]
  have hge : (s + 2) * (360 * B) ≤ (u.length + 1) * ((s + 2) * (360 * B)) := Nat.le_mul_of_pos_left _ (by omega)
  have h2m : 2 * ((u.length + 1) * ((s + 2) * (360 * B))) =
      (u.length + 1) * ((s + 2) * (360 * B)) + (u.length + 1) * ((s + 2) * (360 * B)) := Nat.two_mul _
  rw [hmul, h2m]; vsω

/-- `EvalBound` specification of `sliceMatchCountProg` when `u.length ≤ 2 ^ n`. -/
theorem sliceMatchCountProg_evalBound (n s : Nat) (u : Prefix) (hu : u.length ≤ 2 ^ n) :
    EvalBound sliceMatchCountProg [.pair (.pair (.nat n) (.nat s)) (.word u)]
      (.nat (sliceMatchCount n s u))
      ((circuitCodeBound n s + 2) *
        ((u.length + 1) * ((s + 2) * (360 * (Nat.size (circuitCodeBound n s) + n + s + u.length + 30)))))
      (360 * (Nat.size (circuitCodeBound n s) + n + s + u.length + 30)) :=
  sliceMatchCountProg_evalBound_aux n s _ _ u hu rfl rfl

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
        have hm1 := Nat.mul_le_mul_right (2 ^ (m + 1)) ih
        have hm2 : (bcRatAcc s w m).2 ≤ 2 ^ w.length * ((bcRatAcc s w m).2 * 2 ^ (m + 1)) := by
          simpa [Nat.one_mul, Nat.mul_one] using
            Nat.mul_le_mul (Nat.one_le_two_pow : 1 ≤ 2 ^ w.length)
              (Nat.mul_le_mul_left (bcRatAcc s w m).2 (Nat.one_le_two_pow : 1 ≤ 2 ^ (m + 1)))
        have hsum := Nat.add_le_add hm1 hm2
        rw [← Nat.mul_assoc (2 ^ w.length), ← Nat.add_mul] at hsum
        refine le_trans hsum ?_
        rw [Nat.mul_assoc m (2 ^ w.length), ← Nat.succ_mul]
        simp only [Nat.mul_assoc]; exact Nat.le_refl _
      · dsimp only
        have hu_le : (slicePrefix m w).length ≤ w.length := by
          dsimp only [slicePrefix]
          have : (w.take (sliceEnd m)).length ≤ w.length := by simp [List.length_take]
          rw [List.length_drop]; omega
        have htn_le : 2 ^ (slicePrefix m w).length * sliceMatchCount m (s m) (slicePrefix m w) ≤
            2 ^ w.length * (2 ^ (m + 1) * circuitCodeBound m (s m)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu_le)
            (le_trans (sliceMatchCount_le_bound m (s m) _)
              (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))
        have hm1 := Nat.mul_le_mul_right (2 ^ (m + 1) * circuitCodeBound m (s m)) ih
        have hm2 := Nat.mul_le_mul_right (bcRatAcc s w m).2 htn_le
        have hsum := Nat.add_le_add hm1 hm2
        refine le_trans hsum ?_
        rw [Nat.mul_assoc (2 ^ w.length), Nat.mul_comm (2 ^ (m + 1) * circuitCodeBound m (s m)) (bcRatAcc s w m).2]
        rw [← Nat.mul_assoc (2 ^ w.length), ← Nat.add_mul, Nat.mul_assoc m, ← Nat.succ_mul]
        simp only [Nat.mul_assoc]; exact Nat.le_refl _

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
        rw [Nat.succ_mul]; omega
      · dsimp only
        have hm1 := nat_size_mul_le (2 ^ (m + 1)) (circuitCodeBound m (s m))
        have hm2 := nat_size_mul_le (bcRatAcc s w m).2 (2 ^ (m + 1) * circuitCodeBound m (s m))
        rw [Nat.succ_mul]; omega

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
  have h1 : Nat.size 1 = 1 := rfl
  have hk_sz : Nat.size k ≤ 3 := le_trans (Nat.size_le_size (by omega : k ≤ 4)) (by decide)
  have hk1_sz : Nat.size (k + 1) ≤ 3 := le_trans (Nat.size_le_size (by omega : k + 1 ≤ 5)) (by decide)
  have hpow_sz : Nat.size (2 ^ (k + 1)) = k + 2 := nat_size_pow2 (k + 1)
  have hntd_sz : Nat.size (num * 2 ^ (k + 1)) ≤ B + 8 := by
    have := nat_size_mul_le num (2 ^ (k + 1)); omega
  have hdtd_sz : Nat.size (den * 2 ^ (k + 1)) ≤ B + 8 := by
    have := nat_size_mul_le den (2 ^ (k + 1)); omega
  have hsum_sz : Nat.size (num * 2 ^ (k + 1) + den) ≤ B + 10 := by
    have := nat_size_add_le (num * 2 ^ (k + 1)) den; omega
  have harg_sz : valSize arg ≤ 4 * B := by dsimp only [arg, valSize]; omega
  let e1 : List Val := [.nat k, arg]
  have he1_sz : envSize e1 ≤ 5 * B := by dsimp only [e1, envSize, valSize]; omega
  have hk1 := ebAdd (ebVar 0 e1 (.nat k)) (evalBound_cNat 1 e1) (S := 8 * B)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have htd := ebWkT (ebPow2 hk1 (S := 45 * B) (by omega) (by dsimp only [valSize]; omega))
    (t' := 2 * B) (by dsimp only [valSize]; omega)
  let e2 : List Val := .nat (2 ^ (k + 1)) :: e1
  have he2_sz : envSize e2 ≤ 6 * B := by dsimp only [e2, envSize, valSize]; omega
  have hsd := ebSnd (ebVar 2 e2 arg) (S := 10 * B) (by omega) (by dsimp only [valSize]; omega)
  have hnum_e := ebFst hsd (S := 10 * B) (Nat.le_refl _) (by dsimp only [valSize]; omega)
  have hden_e := ebSnd hsd (S := 10 * B) (Nat.le_refl _) (by dsimp only [valSize]; omega)
  have hmul1 := ebWkT (ebMul hnum_e (ebVar 0 e2 (.nat (2 ^ (k + 1)))) (S := 12 * B)
    (by omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega))
    (t' := 10 * B) (by dsimp only [valSize]; omega)
  have hadd := ebWkT (ebAdd hmul1 hden_e (S := 16 * B)
    (by omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega))
    (t' := 20 * B) (by dsimp only [valSize]; omega)
  have hmul2 := ebWkT (ebMul hden_e (ebVar 0 e2 (.nat (2 ^ (k + 1)))) (S := 16 * B)
    (by omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega))
    (t' := 10 * B) (by dsimp only [valSize]; omega)
  have hpair := ebPairS hadd hmul2 (S := 45 * B) (by omega) (by dsimp only [valSize]; omega)
    (by dsimp only [valSize]; omega)
  exact ebWkT (ebLetS htd hpair) (by dsimp only [valSize]; omega)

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
  have harg_sz : valSize arg ≤ 5 * B := by dsimp only [arg, valSize]; omega
  have he5_sz : envSize e5 ≤ 15 * B := by dsimp only [e5, envSize, valSize]; omega
  have hlen_u := ebWordLen (ebVar 2 e5 (.word u)) (S := 20 * B)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hpowu := ebPow2 hlen_u (S := 24 * B) (by omega) (by dsimp only [valSize]; omega)
  have htn_eb := ebWkT (ebMul hpowu (ebVar 1 e5 (.nat cnt)) (S := 2000 * B) (by omega)
    (by dsimp only [valSize]; omega) (by change envSize e5 + valSize (.nat tn) ≤ 2000 * B; dsimp only [valSize]; omega))
    (t' := 10 * B) (by change _ + _ + valSize (.nat tn) + 1 ≤ 10 * B; dsimp only [valSize]; omega)
  let e6 : List Val := .nat tn :: e5
  have he6_sz : envSize e6 ≤ 18 * B := by dsimp only [e6, envSize, valSize]; omega
  have hk1_e6 := ebAdd (ebVar 5 e6 (.nat k)) (evalBound_cNat 1 e6) (S := 24 * B)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hpowk1 := ebPow2 hk1_e6 (S := 30 * B) (by omega) (by dsimp only [valSize]; omega)
  have htd_eb := ebWkT (ebMul hpowk1 (ebVar 1 e6 (.nat M)) (S := 2000 * B) (by omega)
    (by dsimp only [valSize]; omega) (by change envSize e6 + valSize (.nat td) ≤ 2000 * B; dsimp only [valSize]; omega))
    (t' := 10 * B) (by change _ + _ + valSize (.nat td) + 1 ≤ 10 * B; dsimp only [valSize]; omega)
  let e7 : List Val := .nat td :: e6
  have he7_sz : envSize e7 ≤ 21 * B := by dsimp only [e7, envSize, valSize]; omega
  have hsd := ebSnd (ebVar 7 e7 arg) (S := 30 * B) (by omega) (by dsimp only [valSize]; omega)
  have hnum_e := ebFst hsd (S := 30 * B) (Nat.le_refl _) (by dsimp only [valSize]; omega)
  have hden_e := ebSnd hsd (S := 30 * B) (Nat.le_refl _) (by dsimp only [valSize]; omega)
  have hntd := ebWkT (ebMul hnum_e (ebVar 0 e7 (.nat td)) (S := 60 * B) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)) (t' := 16 * B)
    (by dsimp only [valSize]; omega)
  have htnd := ebWkT (ebMul (ebVar 1 e7 (.nat tn)) hden_e (S := 60 * B) (by dsimp only [valSize]; omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)) (t' := 16 * B)
    (by dsimp only [valSize]; omega)
  have hnew_num := ebWkT (ebAdd hntd htnd (S := 100 * B) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)) (t' := 36 * B)
    (by dsimp only [valSize]; omega)
  have hnew_den := ebWkT (ebMul hden_e (ebVar 0 e7 (.nat td)) (S := 60 * B) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)) (t' := 16 * B)
    (by dsimp only [valSize]; omega)
  have hpair := ebWkT (ebPairS hnew_num hnew_den (S := 2000 * B) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)) (t' := 60 * B)
    (by dsimp only [valSize]; omega)
  exact ebWkT (ebLetS htn_eb (ebLetS htd_eb hpair)) (by omega)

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
  have h1 : Nat.size 1 = 1 := rfl
  have hk_sz : Nat.size k ≤ k := nat_size_le_self k
  have hk1_sz : Nat.size (k + 1) ≤ k + 1 := nat_size_le_self (k + 1)
  have hsk_sz : Nat.size (s k) ≤ s k := nat_size_le_self (s k)
  have hu_le2k : u.length ≤ 2 ^ k := slicePrefix_length_le k w
  have hu_lew : u.length ≤ w.length := by
    dsimp only [u, slicePrefix]
    have : (w.take (sliceEnd k)).length ≤ w.length := by simp [List.length_take]
    rw [List.length_drop]; omega
  have hcnt_le : sliceMatchCount k (s k) u ≤ M := sliceMatchCount_le_bound k (s k) u
  have hcnt_sz : Nat.size (sliceMatchCount k (s k) u) ≤ B := le_trans (Nat.size_le_size hcnt_le) hMsz
  have hpowk_sz : Nat.size (2 ^ k) = k + 1 := nat_size_pow2 k
  have hpowk1_sz : Nat.size (2 ^ (k + 1)) = k + 2 := nat_size_pow2 (k + 1)
  have hst_sz : Nat.size (2 ^ k - 1) ≤ k + 1 := le_trans (Nat.size_le_size (Nat.sub_le _ _)) (by omega)
  have hend_sz : Nat.size (2 ^ (k + 1) - 1) ≤ k + 2 := le_trans (Nat.size_le_size (Nat.sub_le _ _)) (by omega)
  have harg_sz : valSize arg ≤ 5 * B := by dsimp only [arg, valSize]; omega
  let e1 : List Val := [.nat k, arg]
  have he1_sz : envSize e1 ≤ 7 * B := by dsimp only [e1, envSize, valSize]; omega
  have hsk_eb := ebWkT (ebCallS (ebVar 0 e1 (.nat k)) hs (S := 2000 * B)
    (by dsimp only [valSize]; omega) (by omega)) (t' := Ts + 2 * B) (by dsimp only [valSize]; omega)
  let e2 : List Val := .nat (s k) :: e1
  have he2_sz : envSize e2 ≤ 9 * B := by dsimp only [e2, envSize, valSize]; omega
  have hw_v := ebSnd (ebFst (ebVar 2 e2 arg) (S := 18 * B) (by omega) (by dsimp only [valSize]; omega))
    (S := 18 * B) (Nat.le_refl _) (by dsimp only [valSize]; omega)
  have hk1_v := ebAdd (ebVar 1 e2 (.nat k)) (evalBound_cNat 1 e2) (S := 16 * B)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hend_v := ebSub (ebPow2 hk1_v (S := 18 * B) (by omega) (by dsimp only [valSize]; omega))
    (evalBound_cNat 1 e2) (S := 20 * B) (by omega) (by dsimp only [valSize]; omega)
    (by dsimp only [valSize]; omega)
  have htake_len : (w.take (2 ^ (k + 1) - 1)).length ≤ w.length := by simp
  have htake_se : (w.take (sliceEnd k)).length ≤ w.length := by simp
  have hu_eq : (w.take (2 ^ (k + 1) - 1)).drop (2 ^ k - 1) = u := rfl
  have htake_v := ebTakeW hw_v hend_v (S := 30 * B) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hst_v := ebSub (ebPow2 (ebVar 1 e2 (.nat k)) (S := 16 * B) (by dsimp only [valSize]; omega)
      (by dsimp only [valSize]; omega))
    (evalBound_cNat 1 e2) (S := 20 * B) (by omega) (by dsimp only [valSize]; omega)
    (by dsimp only [valSize]; omega)
  have hdrop_len : ((w.take (2 ^ (k + 1) - 1)).drop (2 ^ k - 1)).length ≤ w.length := hu_lew
  have hu_eb := ebWkT (hu_eq ▸ ebDropW htake_v hst_v (S := 2000 * B) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega))
    (t' := 26 * B) (by dsimp only [valSize]; omega)
  let e3 : List Val := .word u :: e2
  have he3_sz : envSize e3 ≤ 11 * B := by dsimp only [e3, envSize, valSize]; omega
  have hks_p := ebPairS (ebVar 2 e3 (.nat k)) (ebVar 1 e3 (.nat (s k))) (S := 20 * B)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hmc_arg := ebWkT (ebPairS hks_p (ebVar 0 e3 (.word u)) (S := 24 * B) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)) (t' := 10 * B)
    (by dsimp only [valSize]; omega)
  have hB_mc : Nat.size M + k + s k + u.length + 30 ≤ 5 * B := by dsimp only [M] at *; omega
  have h360_le : 360 * (Nat.size M + k + s k + u.length + 30) ≤ 1800 * B :=
    le_trans (Nat.mul_le_mul_left 360 hB_mc) (by rw [← Nat.mul_assoc])
  have hTmc : (M + 2) * ((u.length + 1) * ((s k + 2) * (360 * (Nat.size M + k + s k + u.length + 30)))) ≤
      (M + 2) * ((w.length + 1) * ((s k + 2) * (1800 * B))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right hu_lew 1) (Nat.mul_le_mul_left _ h360_le))
  have hS_mc : envSize e3 + 360 * (Nat.size (circuitCodeBound k (s k)) + k + s k + u.length + 30) ≤ 2000 * B :=
    le_trans (Nat.add_le_add he3_sz h360_le) (by omega)
  have hcnt_eb := ebWkT (ebCallS hmc_arg (sliceMatchCountProg_evalBound k (s k) u hu_le2k) (S := 2000 * B)
    (by omega) hS_mc) (t' := 10 * B + (M + 2) * ((w.length + 1) * ((s k + 2) * (1800 * B))) + 1)
    (Nat.add_le_add_right (Nat.add_le_add_left hTmc (10 * B)) 1)
  let e4 : List Val := .nat (sliceMatchCount k (s k) u) :: e3
  have he4_sz : envSize e4 ≤ 13 * B := by dsimp only [e4, envSize, valSize]; omega
  have hcb_arg := ebWkT (ebPairS (ebVar 3 e4 (.nat k)) (ebVar 2 e4 (.nat (s k))) (S := 24 * B)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega))
    (t' := 6 * B) (by dsimp only [valSize]; omega)
  have hcb_sz := circuitCodeBound_sz_bound k (s k)
  have hcb_w : s k * (2 * Nat.size (k + s k) + 6) + Nat.size k + Nat.size (s k) + 20 ≤ 30 * B := by omega
  have hcb_32 : 32 * (s k * (2 * Nat.size (k + s k) + 6) + Nat.size k + Nat.size (s k) + 20) ≤ 1000 * B :=
    le_trans (Nat.mul_le_mul_left 32 hcb_w) (by rw [← Nat.mul_assoc]; omega)
  have hS_cb : envSize e4 + 32 * (s k * (2 * Nat.size (k + s k) + 6) + Nat.size k + Nat.size (s k) + 20) ≤ 2000 * B :=
    le_trans (Nat.add_le_add he4_sz hcb_32) (by omega)
  have hcb_eb := ebWkT (ebCallS hcb_arg (circuitCodeBoundProg_evalBound k (s k)) (S := 2000 * B)
    (by omega) hS_cb) (t' := 6 * B + (s k + 2) * (1000 * B) + 1)
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (s k + 2) hcb_32) (6 * B)) 1)
  have htail_eb := bcStepLargeTailProg_evalBound k (s k) num den M (sliceMatchCount k (s k) u) B w u
    hnum hden hw hk hsk hu_lew hMsz hcnt_sz hB
  refine ebWkT (ebLetS hsk_eb (ebLetS hu_eb (ebLetS hcnt_eb (ebLetS hcb_eb htail_eb)))) ?_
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
    omega
  have hsplit : (M + 2) * ((w.length + 1) * ((s k + 2) * (3000 * B))) =
      (M + 2) * ((w.length + 1) * ((s k + 2) * (1800 * B))) +
      (M + 2) * ((w.length + 1) * ((s k + 2) * (1000 * B))) +
      (M + 2) * ((w.length + 1) * ((s k + 2) * (200 * B))) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; refine congrArg ((M + 2) * ·) ?_
    rw [← Nat.mul_add, ← Nat.mul_add]; refine congrArg ((w.length + 1) * ·) ?_
    rw [← Nat.mul_add, ← Nat.mul_add]; exact congrArg ((s k + 2) * ·) (by rw [← Nat.add_mul, ← Nat.add_mul])
  omega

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
  have h5 : Nat.size 5 = 3 := rfl
  have hk_sz : Nat.size k ≤ k := nat_size_le_self k
  have harg_sz : valSize arg ≤ 5 * B := by dsimp only [arg, valSize]; omega
  let e0 : List Val := [arg]
  have he0_sz : envSize e0 ≤ 5 * B := by dsimp only [e0, envSize, valSize]; omega
  have hf1 := ebFst (ebVar 0 e0 arg) (S := 14 * B) (by omega) (by dsimp only [valSize]; omega)
  have hk_eb := ebWkT (ebFst hf1 (S := 2000 * B) (by omega) (by dsimp only [valSize]; omega))
    (t' := 12 * B) (by dsimp only [valSize]; omega)
  let e1 : List Val := [.nat k, arg]
  have he1_sz : envSize e1 ≤ 7 * B := by dsimp only [e1, envSize, valSize]; omega
  have hcond := ebWkT (ebLtN (ebVar 0 e1 (.nat k)) (evalBound_cNat 5 e1) (S := 2000 * B)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega) (by omega)) (t' := 4 * B)
    (by dsimp only [valSize]; omega)
  by_cases hk5 : k < 5
  · have hbr := ebWkS (bcStepSmallProg_evalBound k num den B w hk5 hnum hden hw hB)
      (s' := 2000 * B) (by omega)
    have hif := ebIfTrueS (e := bcStepLargeProg sProg) (S := 2000 * B) hcond
      (by simp [Val.asBool, hk5]) hbr
    have hfull := ebLetS hk_eb hif
    have hst_eq : st = (num * 2 ^ (k + 1) + den, den * 2 ^ (k + 1)) := by
      simp [st, bcRatStep, hk5]
    rw [hst_eq]
    exact ebWkT hfull (by dsimp only [M]; omega)
  · have hbr := bcStepLargeProg_evalBound sProg s k num den B Ts Ss w (by omega) hs hnum hden hw hk hsk hMsz hSs hB
    have hif := ebIfFalseS (t := bcStepSmallProg) (S := 2000 * B) hcond
      (by simp [Val.asBool, hk5]) hbr
    have hfull := ebLetS hk_eb hif
    have hst_eq : st =
        (num * (2 ^ (k + 1) * M) + (2 ^ (slicePrefix k w).length * sliceMatchCount k (s k) (slicePrefix k w)) * den,
         den * (2 ^ (k + 1) * M)) := by
      simp [st, bcRatStep, hk5, M]
    rw [hst_eq]
    exact ebWkT hfull (by dsimp only [M]; omega)

private theorem bcMartingaleTailProg_evalBound (K acc1 acc2 A : Nat) (w : Prefix)
    (hK_le_w : K ≤ w.length) (hw_le_A : w.length + 30 ≤ A)
    (hnum_sz : Nat.size acc1 ≤ A) (hden_sz : Nat.size acc2 ≤ A) :
    EvalBound bcMartingaleTailProg [.pair (.nat acc1) (.nat acc2), .nat K, .word w]
      (.pair (.nat (acc1 * 2 ^ (K + 1) + acc2)) (.nat (acc2 * 2 ^ (K + 1))))
      (65 * A) (2100 * A) := by
  have h1 : Nat.size 1 = 1 := rfl
  have hK_sz : Nat.size K ≤ w.length := le_trans (nat_size_le_self K) hK_le_w
  have hK1_sz : Nat.size (K + 1) ≤ K + 1 := nat_size_le_self (K + 1)
  have hpowK1_sz : Nat.size (2 ^ (K + 1)) = K + 2 := nat_size_pow2 (K + 1)
  let e2 : List Val := [.pair (.nat acc1) (.nat acc2), .nat K, .word w]
  have he2_sz : envSize e2 ≤ 5 * A := by dsimp only [e2, envSize, valSize]; omega
  have htden_eb := ebWkT (ebPow2 (ebAdd (ebVar 1 e2 (.nat K)) (evalBound_cNat 1 e2) (S := 12 * A)
      (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega))
    (S := 2100 * A) (by omega) (by dsimp only [valSize]; omega)) (t' := 10 * A)
    (by dsimp only [valSize]; omega)
  let e3 : List Val := .nat (2 ^ (K + 1)) :: e2
  have he3_sz : envSize e3 ≤ 7 * A := by dsimp only [e3, envSize, valSize]; omega
  have hm_num := nat_size_mul_le acc1 (2 ^ (K + 1))
  have hfin_num_sz : Nat.size (acc1 * 2 ^ (K + 1) + acc2) ≤ 3 * A := by
    have := nat_size_add_le (acc1 * 2 ^ (K + 1)) acc2; omega
  have hfin_den_sz : Nat.size (acc2 * 2 ^ (K + 1)) ≤ 3 * A := by
    have := nat_size_mul_le acc2 (2 ^ (K + 1)); omega
  have ha1 := ebFst (ebVar 1 e3 (.pair (.nat acc1) (.nat acc2))) (S := 14 * A)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have ha2 := ebSnd (ebVar 1 e3 (.pair (.nat acc1) (.nat acc2))) (S := 14 * A)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hm1 := ebWkT (ebMul ha1 (ebVar 0 e3 (.nat (2 ^ (K + 1)))) (S := 24 * A) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)) (t' := 12 * A)
    (by dsimp only [valSize]; omega)
  have hadd_f := ebWkT (ebAdd hm1 ha2 (S := 40 * A) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)) (t' := 24 * A)
    (by dsimp only [valSize]; omega)
  have hm2 := ebWkT (ebMul ha2 (ebVar 0 e3 (.nat (2 ^ (K + 1)))) (S := 40 * A) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)) (t' := 12 * A)
    (by dsimp only [valSize]; omega)
  have hpair_f := ebWkT (ebPairS hadd_f hm2 (S := 2100 * A) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)) (t' := 50 * A)
    (by dsimp only [valSize]; omega)
  exact ebWkT (ebLetS htden_eb hpair_f) (by omega)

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
  have h1 : Nat.size 1 = 1 := rfl
  have h0 : Nat.size 0 = 0 := rfl
  have hA_ge_B : B ≤ A := Nat.le_mul_of_pos_right B (by omega)
  have hacc_A : (K + 1) * B + K + w.length + 40 ≤ A := hacc_bound
  have hA30 : 30 ≤ A := by omega
  have hK_le_w : K ≤ w.length :=
    Nat.le_of_lt_succ (Nat.log_lt_self 2 (by omega : w.length + 1 ≠ 0))
  have h1 : Nat.size 1 = 1 := rfl
  have hK_sz : Nat.size K ≤ w.length := le_trans (nat_size_le_self K) hK_le_w
  have hK1_sz : Nat.size (K + 1) ≤ K + 1 := nat_size_le_self (K + 1)
  let e1 : List Val := [.nat K, .word w]
  have he1_sz : envSize e1 ≤ 2 * A := by dsimp only [e1, envSize, valSize]; omega
  have hbound := ebWkT (ebAdd (ebVar 0 e1 (.nat K)) (evalBound_cNat 1 e1) (S := 10 * A)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega))
    (t' := 6 * A) (by dsimp only [valSize]; omega)
  have hinit := ebWkT (ebPairS (evalBound_cNat 0 e1) (evalBound_cNat 1 e1) (S := 10 * A)
    (by omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega))
    (t' := 6 * A) (by dsimp only [valSize]; omega)
  let Inv : Nat → Val → Prop := fun m acc =>
    acc = .pair (.nat (bcRatAcc s w m).1) (.nat (bcRatAcc s w m).2)
  have hD_all : ∀ k < K + 1, k + 2 + Nat.size (circuitCodeBound k (s k)) ≤ B := by
    intro k hk; obtain ⟨_, _, _, _, _, _, _, _, hB⟩ := hspec k (by omega); exact hB
  have hloop := ebForLoopS (T_step := Tstep) (S_step := 2100 * A) Inv hbound hinit rfl
    (by omega) (by omega)
    (fun k acc hlt hacc => by
      dsimp only [Inv] at hacc
      subst hacc
      have hk_leK : k ≤ K := by omega
      obtain ⟨Ts, Ss, hs_eb, hTs, hSs, hsk_S, hS_B, hM_le, hM_B⟩ := hspec k hk_leK
      have hden_sz : Nat.size (bcRatAcc s w k).2 ≤ k * B + 1 :=
        bcRatAcc_den_size_le s w B k (fun j hj => hD_all j (by omega))
      have hkB : k * B ≤ (K + 1) * B := Nat.mul_le_mul_right B (by omega)
      have hnum_sz : Nat.size (bcRatAcc s w k).1 ≤ A := by
        have h1 := Nat.size_le_size (bcRatAcc_num_le s w k)
        have h3 := nat_size_mul_le (k * 2 ^ w.length) (bcRatAcc s w k).2
        have h4 := nat_size_mul_le k (2 ^ w.length)
        have h5 : Nat.size (2 ^ w.length) = w.length + 1 := nat_size_pow2 w.length
        have h6 : Nat.size k ≤ K := le_trans (nat_size_le_self k) hk_leK
        omega
      have hden_A : Nat.size (bcRatAcc s w k).2 ≤ A := by omega
      have hk_sz' : Nat.size k ≤ A := le_trans (nat_size_le_self k) (by omega)
      let f0 : List Val := .pair (.nat (bcRatAcc s w k).1) (.nat (bcRatAcc s w k).2) :: .nat k :: e1
      have hf0_sz : envSize f0 ≤ 6 * A := by dsimp only [f0, envSize, valSize]; omega
      have hkw := ebPairS (ebVar 1 f0 (.nat k)) (ebVar 3 f0 (.word w)) (S := 12 * A)
        (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
      have harg := ebWkT (ebPairS hkw (ebVar 0 f0 (.pair (.nat (bcRatAcc s w k).1) (.nat (bcRatAcc s w k).2)))
          (S := 20 * A) (by omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega))
        (t' := 12 * A) (by dsimp only [valSize]; omega)
      have hstep_eb := bcStepProg_evalBound sProg s k (bcRatAcc s w k).1 (bcRatAcc s w k).2 A Ts Ss w
        hs_eb hnum_sz hden_A (by omega) (by omega) (by omega) (by omega) (by omega) hA30
      have hcall := ebCallS harg hstep_eb (S := 2100 * A) (by omega) (by omega)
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
        omega
      have hsplit : (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) =
          (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3000 * A))) +
          (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (100 * A))) := by
        rw [← Nat.mul_add]; refine congrArg ((Mmax + 2) * ·) ?_
        rw [← Nat.mul_add]; refine congrArg ((w.length + 1) * ·) ?_
        rw [← Nat.mul_add]; exact congrArg ((Smax + 2) * ·) (by rw [← Nat.add_mul])
      dsimp only [Tstep, valSize]; omega)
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
  have h1 : Nat.size 1 = 1 := rfl
  have hA_ge_B : B ≤ A := Nat.le_mul_of_pos_right B (by omega)
  have hacc_A : (K + 1) * B + K + w.length + 40 ≤ A := hacc_bound
  have hK_le_w : K ≤ w.length :=
    Nat.le_of_lt_succ (Nat.log_lt_self 2 (by omega : w.length + 1 ≠ 0))
  have hlog_sz : Nat.size (Nat.log 2 (w.length + 1)) ≤ w.length :=
    le_trans (nat_size_le_self K) hK_le_w
  have hK1_sz : Nat.size (K + 1) ≤ K + 1 := nat_size_le_self (K + 1)
  have hw_sz : Nat.size w.length ≤ w.length := nat_size_le_self w.length
  have hw1_sz : Nat.size (w.length + 1) ≤ w.length + 1 := nat_size_le_self (w.length + 1)
  let e0 : List Val := [.word w]
  have he0_sz : envSize e0 ≤ A := by dsimp only [e0, envSize, valSize]; omega
  have hwlen := ebWordLen (ebVar 0 e0 (.word w)) (S := 4 * A)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hw1 := ebAdd hwlen (evalBound_cNat 1 e0) (S := 8 * A) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hK_eb := ebWkT (ebLog2 hw1 (S := 2100 * A) (by omega) (by dsimp only [valSize]; omega))
    (t' := 10 * A) (by dsimp only [valSize]; omega)
  have hloop_eb := bcMartingaleLoop_evalBound sProg s w B Tmax Mmax Smax hspec hacc_bound hw_le
  set acc := bcRatAcc s w (K + 1)
  obtain ⟨hacc_den_pos, hacc_q⟩ := bcRatAcc_spec s w (K + 1)
  have hD_all : ∀ k < K + 1, k + 2 + Nat.size (circuitCodeBound k (s k)) ≤ B := by
    intro k hk; obtain ⟨_, _, _, _, _, _, _, _, hB⟩ := hspec k (by omega); exact hB
  have h6 : Nat.size acc.2 ≤ (K + 1) * B + 1 := bcRatAcc_den_size_le s w B (K + 1) hD_all
  have hden_sz : Nat.size acc.2 ≤ A := by omega
  have hnum_sz : Nat.size acc.1 ≤ A := by
    have h2 := Nat.size_le_size (bcRatAcc_num_le s w (K + 1))
    have h3 := nat_size_mul_le ((K + 1) * 2 ^ w.length) acc.2
    have h4 := nat_size_mul_le (K + 1) (2 ^ w.length)
    have h5 : Nat.size (2 ^ w.length) = w.length + 1 := nat_size_pow2 w.length
    dsimp only [acc] at *; omega
  have htail_eb := bcMartingaleTailProg_evalBound K acc.1 acc.2 A w hK_le_w (by omega) hnum_sz hden_sz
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
  · refine ebWkT hfull ?_
    set Tstep : Nat := Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 180 * A
    change 10 * A + (6 * A + 6 * A + 1 + (K + 1) * Tstep + 65 * A + 1) + 1 ≤
        (K + 2) * (Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 200 * A)
    have hmul : (K + 2) * (Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 200 * A) =
        (Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 200 * A) +
        (K + 1) * (Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 200 * A) := by
      rw [Nat.succ_mul, Nat.add_comm]
    have hstep_le : (K + 1) * Tstep ≤
        (K + 1) * (Tmax + (Mmax + 2) * ((w.length + 1) * ((Smax + 2) * (3100 * A))) + 200 * A) :=
      Nat.mul_le_mul_left _ (by dsimp only [Tstep]; omega)
    rw [hmul]; omega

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
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hnum := ebMul (evalBound_cNat p env) hp2 (S := 4 * (Nat.size p + Nat.size q + n + 10))
    (by omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hden := ebMul (evalBound_cNat q env) (ebVar 0 env (.nat n))
    (S := 4 * (Nat.size p + Nat.size q + n + 10))
    (by omega) (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  have hdiv := ebDiv hnum hden (S := S) (by omega)
    (by dsimp only [valSize]; omega) (by dsimp only [valSize]; omega)
  exact ebWkT hdiv (by dsimp only [valSize]; omega)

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
        · have hle := le_trans (Nat.mul_le_mul_left _ h4) hmul
          have hfactor : p * ((p * 2 ^ k) / (q * k) * (4 * k)) ≤ p * 2 ^ k := by
            have heq : (p * 2 ^ k) / (q * k) * (4 * p * k) =
                p * ((p * 2 ^ k) / (q * k) * (4 * k)) := by ac_rfl
            rwa [← heq]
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
            have hbase := Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h1
            exact le_trans (Nat.pow_le_pow_left hbase _) (Nat.pow_le_pow_right (by decide) hsk0)
          rw [Nat.pow_one] at h2
          exact Nat.mul_le_mul (by omega) h2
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
      have heq : B * (K + 2) = (K + 1) * B + B := by rw [Nat.mul_comm B, Nat.succ_mul]
      have hKw : K + w.length + 40 ≤ B := by dsimp only [B]; omega
      omega) (by dsimp only [B]; omega)
  refine ⟨num, den, hden, hq_eq, heb.1, le_trans heb.2.2 ?_⟩
  have hB_le : B ≤ 16 * (Nat.size p + Nat.size q + 100) * (w.length + 1) := by
    have hwl := Nat.le_mul_of_pos_left w.length (by omega : 0 < Nat.size p + Nat.size q + 100)
    have hsum : Nat.size p + Nat.size q + w.length + 100 ≤
        (Nat.size p + Nat.size q + 100) * (w.length + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    dsimp only [B]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 16 hsum
  have hmul := Nat.mul_le_mul hB_le (by omega : K + 2 ≤ 2 * (w.length + 1))
  have heq : 2100 * ((16 * (Nat.size p + Nat.size q + 100) * (w.length + 1)) * (2 * (w.length + 1))) =
      67200 * (Nat.size p + Nat.size q + 100) * (w.length + 1) ^ 2 := by
    set X := Nat.size p + Nat.size q + 100; set W := w.length + 1
    rw [Nat.pow_two]; ring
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

private theorem polySizeProg_evalBound_aux (c d n B : Nat)
    (hB : B = Nat.size c + (d + 1) * (n + 1) + d + 20) :
    EvalBound (polySizeProg c d) [.nat n] (.nat (c * (n + 1) ^ d)) ((d + 2) * (16 * B)) (16 * B) := by
  let env : List Val := [.nat n]
  have hn1_sz : Nat.size (n + 1) ≤ n + 1 := nat_size_le_self (n + 1)
  have hpow_sz : Nat.size ((n + 1) ^ d) ≤ d * (n + 1) + 1 :=
    le_trans (nat_size_pow_le (n + 1) d) (Nat.add_le_add_right (Nat.mul_le_mul_left d hn1_sz) 1)
  have hmul_sz : Nat.size (c * (n + 1) ^ d) ≤ Nat.size c + d * (n + 1) + 1 :=
    le_trans (nat_size_mul_le c ((n + 1) ^ d)) (Nat.add_le_add_left hpow_sz _)
  have hn_sz : Nat.size n ≤ n := nat_size_le_self n
  have hd_sz : Nat.size d ≤ d := nat_size_le_self d
  have hdn_B : n + 1 ≤ (d + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
  have hd_mul_B : d * (n + 1) ≤ (d + 1) * (n + 1) := Nat.mul_le_mul_right _ (Nat.le_succ d)
  have h1_sz : Nat.size 1 = 1 := rfl
  have henv : envSize [.nat n] ≤ B := by dsimp only [envSize, valSize]; omega
  have hn1 := ebWkT (ebAdd (ebVar 0 [.nat n] (.nat n)) (evalBound_cNat 1 [.nat n]) (S := 4 * B)) (t' := 5 * B) (by vsω)
  have harg := ebWkT (ebPairS hn1 (evalBound_cNat d [.nat n]) (S := 4 * B)) (t' := 10 * B) (by vsω)
  have hpow_S : 8 * (d * Nat.size (n + 1) + Nat.size (n + 1) + Nat.size d + 10) ≤ 8 * B := by
    refine Nat.mul_le_mul_left 8 ?_
    have hmul : d * Nat.size (n + 1) + Nat.size (n + 1) ≤ (d + 1) * (n + 1) := by
      rw [Nat.succ_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left d hn1_sz) hn1_sz
    omega
  have hcall := ebWkT (ebCallS harg (powNatProg_evalBound (n + 1) d) (S := 12 * B))
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (d + 1) hpow_S) (10 * B)) 1)
  refine ebWkT (ebMul (evalBound_cNat c [.nat n]) hcall (S := 16 * B)) ?_
  have hm2 : (d + 2) * (16 * B) = 16 * B + (d + 1) * (16 * B) := by rw [Nat.succ_mul, Nat.add_comm ((d + 1) * _)]
  have hm_step := Nat.mul_le_mul_left (d + 1) (show 8 * B ≤ 16 * B by omega)
  rw [hm2]; vsω

/-- `EvalBound` specification of `polySizeProg c d`. -/
theorem polySizeProg_evalBound (c d n : Nat) :
    let S := 16 * (Nat.size c + (d + 1) * (n + 1) + d + 20)
    EvalBound (polySizeProg c d) [.nat n] (.nat (c * (n + 1) ^ d)) ((d + 2) * S) S := by
  intro S
  exact polySizeProg_evalBound_aux c d n (Nat.size c + (d + 1) * (n + 1) + d + 20) rfl

private theorem circuitCodeBound_size_poly (k s : Nat) :
    Nat.size (circuitCodeBound k s) ≤ (s + 1) * (2 * (k + s) + 10) := by
  dsimp only [circuitCodeBound, gateRadix]
  have hW : Nat.size (k + s) ≤ k + s := nat_size_le_self (k + s)
  have h16W : Nat.size (16 * (k + s)) ≤ k + s + 5 := by
    have h16 : Nat.size 16 ≤ 5 := by decide
    have := nat_size_mul_le 16 (k + s); omega
  have hR : Nat.size (16 * (k + s) * (k + s)) ≤ 2 * (k + s) + 5 :=
    le_trans (nat_size_mul_le (16 * (k + s)) (k + s)) (by have := Nat.add_le_add h16W hW; omega)
  have hpow : Nat.size ((16 * (k + s) * (k + s)) ^ s) ≤ s * (2 * (k + s) + 5) + 1 :=
    le_trans (nat_size_pow_le _ s) (Nat.add_le_add_right (Nat.mul_le_mul_left s hR) 1)
  have h2W : Nat.size (2 * (k + s)) ≤ k + s + 2 := by
    have h2 : Nat.size 2 ≤ 2 := by decide
    have := nat_size_mul_le 2 (k + s); omega
  have hhd : Nat.size (2 + 2 * (k + s)) ≤ k + s + 4 := by
    have h2 : Nat.size 2 = 2 := rfl
    have := nat_size_add_le 2 (2 * (k + s)); omega
  have hmul : Nat.size ((2 + 2 * (k + s)) * (16 * (k + s) * (k + s)) ^ s) ≤
      (k + s + 4) + (s * (2 * (k + s) + 5) + 1) :=
    le_trans (nat_size_mul_le _ _) (Nat.add_le_add hhd hpow)
  have hs5 : s * (2 * (k + s) + 5) ≤ s * (2 * (k + s) + 10) :=
    Nat.mul_le_mul_left s (Nat.add_le_add_left (by decide) _)
  have hhead : k + s + 4 + 1 ≤ 2 * (k + s) + 10 := by omega
  calc Nat.size ((2 + 2 * (k + s)) * (16 * (k + s) * (k + s)) ^ s)
      ≤ (k + s + 4 + 1) + s * (2 * (k + s) + 5) := le_trans hmul (by omega)
    _ ≤ (2 * (k + s) + 10) + s * (2 * (k + s) + 10) := Nat.add_le_add hhead hs5
    _ = (s + 1) * (2 * (k + s) + 10) := (Nat.add_comm (2 * (k + s) + 10) _).trans (Nat.succ_mul s _).symm

private theorem bcMartingale_poly_time_bound_aux (c d wlen K L C Smax E Mmax Tmax B Q : Nat)
    (hL_pos : 1 ≤ L) (hK_le_L : K ≤ L) (hw_lt_2L : wlen + 1 < 2 ^ L)
    (hSmax : Smax = c * (L + 1) ^ d) (hE : E = (Smax + 1) * (2 * (L + Smax) + 10))
    (hMmax : Mmax = 2 ^ E)
    (hTmax : Tmax = (d + 2) * (16 * (Nat.size c + (d + 1) * (L + 1) + d + 20)))
    (hB : B = wlen + E + Tmax + Smax + L + 100)
    (hQ : Q = 8 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2))
    (hC : C = 48 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) + 40) :
    (K + 2) * (Tmax + (Mmax + 2) * ((wlen + 1) * ((Smax + 2) * (3100 * (B * (K + 2))))) +
      200 * (B * (K + 2))) ≤ 2 ^ (C * L ^ (2 * d + 2)) := by
  have h2_pos : 0 < 2 := by decide
  have hLPow : ∀ m ≤ 2 * d + 2, L ^ m ≤ L ^ (2 * d + 2) := fun _ hm => Nat.pow_le_pow_right hL_pos hm
  have h1_Lpow : 1 ≤ L ^ (2 * d + 2) := Nat.one_le_pow _ _ hL_pos
  have hL_Lpow : L ≤ L ^ (2 * d + 2) := le_trans (Nat.pow_one L).symm.le (hLPow 1 (by omega))
  have hSmax_le : Smax ≤ (c + 1) * 2 ^ d * L ^ d := by
    have hL1 : (L + 1) ^ d ≤ 2 ^ d * L ^ d := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (Nat.two_mul L ▸ Nat.add_le_add_left hL_pos L) d
    rw [hSmax, Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.le_succ c) hL1
  have hc2L_pos : 1 ≤ (c + 1) * 2 ^ d * L ^ d :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c) Nat.one_le_two_pow) (Nat.one_le_pow _ _ hL_pos)
  have hS1_le : Smax + 1 ≤ 2 * ((c + 1) * 2 ^ d * L ^ d) := by rw [Nat.two_mul]; exact Nat.add_le_add hSmax_le hc2L_pos
  let X := (c + 1) * 2 ^ d * L ^ (d + 1)
  have h1X : 1 ≤ X := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c) Nat.one_le_two_pow) (Nat.one_le_pow _ _ hL_pos)
  have hLX : L ≤ X := le_trans (le_trans (Nat.pow_one L).symm.le (Nat.pow_le_pow_right hL_pos (by omega)))
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos c) Nat.one_le_two_pow))
  have hSX : Smax ≤ X := le_trans hSmax_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL_pos (by omega)))
  have hLS_le : 2 * (L + Smax) + 10 ≤ 14 * X := by omega
  have hE_le : E ≤ 28 * (c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 2) := by
    have h1 := hE ▸ Nat.mul_le_mul hS1_le hLS_le
    have h2 : 2 * ((c + 1) * 2 ^ d * L ^ d) * (14 * X) = 28 * (c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 1) := by
      have hp2 : 2 ^ d * 2 ^ d = 2 ^ (2 * d) := by rw [← Nat.pow_add, Nat.two_mul]
      have hpL : L ^ d * L ^ (d + 1) = L ^ (2 * d + 1) := by rw [← Nat.pow_add, Nat.two_mul, Nat.add_assoc]
      calc 2 * ((c + 1) * 2 ^ d * L ^ d) * (14 * ((c + 1) * 2 ^ d * L ^ (d + 1)))
          = (2 * 14) * (c + 1) * (c + 1) * (2 ^ d * 2 ^ d) * (L ^ d * L ^ (d + 1)) := by ac_rfl
        _ = 28 * (c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 1) := by rw [hp2, hpL]
    exact le_trans h1 (h2 ▸ Nat.mul_le_mul_left _ (hLPow (2 * d + 1) (by omega)))
  have hQ_eq : Q = 32 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d) * L ^ (2 * d + 2) := by
    have h22 : 2 ^ (2 * d + 2) = 4 * 2 ^ (2 * d) := by rw [Nat.pow_add, Nat.mul_comm _ (2 ^ 2)]
    calc Q = (8 * 4) * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d) * L ^ (2 * d + 2) := by rw [hQ, h22]; ac_rfl
      _ = 32 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d) * L ^ (2 * d + 2) := rfl
  have hE_Q : E ≤ Q := by
    refine le_trans hE_le ?_
    calc 28 * (c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 2)
        = 28 * ((c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 2)) := by ac_rfl
      _ ≤ 32 * (d + 2) * ((c + 1) * (c + 1) * 2 ^ (2 * d) * L ^ (2 * d + 2)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = Q := by rw [hQ_eq]; ac_rfl
  have hQ_pos : 64 * L ^ (2 * d + 2) ≤ Q := by
    have hcc : 1 ≤ (c + 1) * (c + 1) := Nat.mul_pos (Nat.succ_pos c) (Nat.succ_pos c)
    have h16 : 16 ≤ 8 * (c + 1) * (c + 1) * (d + 2) := by
      have : 8 ≤ 8 * (c + 1) * (c + 1) := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right 8 hcc
      exact le_trans (by omega : 16 ≤ 8 * 2) (Nat.mul_le_mul this (by omega))
    have h22 : 4 ≤ 2 ^ (2 * d + 2) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right h2_pos (by omega))
    rw [hQ]; exact Nat.mul_le_mul_right _ (le_trans (by decide : 64 ≤ 16 * 4) (Nat.mul_le_mul h16 h22))
  have hL_Q : L ≤ Q := le_trans hL_Lpow (le_trans (Nat.le_mul_of_pos_left _ (by decide)) hQ_pos)
  have hSmax_Q : Smax ≤ Q := by
    have h1 := Nat.mul_le_mul
      (Nat.mul_le_mul_left (c + 1) (Nat.pow_le_pow_right h2_pos (by omega : d ≤ 2 * d + 2))) (hLPow d (by omega))
    have hfac : c + 1 ≤ 8 * (c + 1) * (c + 1) * (d + 2) := by
      have hp : 1 ≤ 8 * (c + 1) * (d + 2) := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos c)) (Nat.succ_pos _)
      calc c + 1 ≤ (c + 1) * (8 * (c + 1) * (d + 2)) := Nat.le_mul_of_pos_right _ hp
        _ = 8 * (c + 1) * (c + 1) * (d + 2) := by ac_rfl
    exact le_trans hSmax_le (le_trans h1 (hQ ▸ Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfac)))
  have hTmax_50Q : Tmax ≤ 50 * Q := by
    let Y := (c + 1) * (d + 2) * L
    have hY1 : 1 ≤ Y := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos c) (Nat.succ_pos _)) hL_pos
    have hcY : Nat.size c ≤ Y := le_trans (nat_size_le_self c)
      (le_trans (Nat.le_succ c) (by
        dsimp only [Y]; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) hL_pos)))
    have hdl : (d + 1) * (L + 1) ≤ 2 * Y := by
      have hm := Nat.mul_le_mul (Nat.le_succ (d + 1)) (Nat.two_mul L ▸ Nat.add_le_add_left hL_pos L)
      have h3 : (d + 2) * (2 * L) ≤ 2 * Y := by
        calc (d + 2) * (2 * L) = 2 * ((d + 2) * L) := by ac_rfl
          _ ≤ 2 * Y := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right L (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)))
      exact le_trans hm h3
    have hdY : d + 2 ≤ Y := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)) (Nat.le_mul_of_pos_right _ hL_pos)
    have hT1 : Tmax ≤ 368 * (c + 1) * (d + 2) * (d + 2) * L := by
      have hm := Nat.mul_le_mul_left ((d + 2) * 16) (by omega : Nat.size c + (d + 1) * (L + 1) + d + 20 ≤ 23 * Y)
      have hl : (d + 2) * 16 * (Nat.size c + (d + 1) * (L + 1) + d + 20) = Tmax := by rw [hTmax, Nat.mul_assoc]
      have hr : (d + 2) * 16 * (23 * ((c + 1) * (d + 2) * L)) = (16 * 23) * (c + 1) * (d + 2) * (d + 2) * L := by ac_rfl
      rw [hl] at hm; exact hm.trans hr.le
    have hT2 : 368 * (c + 1) * (d + 2) * (d + 2) * L ≤ 368 * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _
        (le_trans (Nat.lt_two_pow_self (n := d + 2)).le (Nat.pow_le_pow_right h2_pos (by omega)))) hL_Lpow
    have hT3 : 368 * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) ≤ 50 * Q := by
      have hcoef : 368 * (c + 1) * (d + 2) ≤ 400 * (c + 1) * (c + 1) * (d + 2) := by
        calc 368 * (c + 1) * (d + 2) = 368 * ((c + 1) * (d + 2)) := by ac_rfl
          _ ≤ 400 * (c + 1) * ((c + 1) * (d + 2)) := Nat.mul_le_mul_right _ (by omega)
          _ = 400 * (c + 1) * (c + 1) * (d + 2) := by ac_rfl
      calc 368 * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2)
          ≤ 400 * (c + 1) * (c + 1) * (d + 2) * (2 ^ (2 * d + 2) * L ^ (2 * d + 2)) := by
              rw [Nat.mul_assoc _ (2 ^ _) (L ^ _)]; exact Nat.mul_le_mul_right _ hcoef
        _ = 50 * Q := by rw [hQ]; calc 400 * (c + 1) * (c + 1) * (d + 2) * (2 ^ (2 * d + 2) * L ^ (2 * d + 2))
            = (50 * 8) * (c + 1) * (c + 1) * (d + 2) * (2 ^ (2 * d + 2) * L ^ (2 * d + 2)) := rfl
          _ = 50 * (8 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2)) := by ac_rfl
    exact le_trans hT1 (le_trans hT2 hT3)
  have hQ_1 : 1 ≤ Q := le_trans (by omega : 1 ≤ 64 * 1) (le_trans (Nat.mul_le_mul_left 64 h1_Lpow) hQ_pos)
  have hQ_pow : Q ≤ 2 ^ Q := Nat.lt_two_pow_self.le
  have h2L_Q : 2 ^ L ≤ 2 ^ Q := Nat.pow_le_pow_right h2_pos hL_Q
  have hB_pow : B ≤ 2 ^ (Q + 9) := by
    have hB1 : B ≤ 2 ^ L + 153 * Q := by omega
    have h153 : 153 * Q ≤ 2 ^ (Q + 8) := by
      calc 153 * Q ≤ 2 ^ 8 * 2 ^ Q := Nat.mul_le_mul (by decide) hQ_pow
        _ = 2 ^ (Q + 8) := by rw [← Nat.pow_add, Nat.add_comm]
    have hsum : B ≤ 2 ^ (Q + 8) + 2 ^ (Q + 8) :=
      le_trans hB1 (Nat.add_le_add (le_trans h2L_Q (Nat.pow_le_pow_right h2_pos (by omega))) h153)
    rwa [← Nat.mul_two, ← Nat.pow_succ] at hsum
  have hK2_pow : K + 2 ≤ 2 ^ (Q + 2) := le_trans (by omega : K + 2 ≤ Q + 2) Nat.lt_two_pow_self.le
  have hA_pow : B * (K + 2) ≤ 2 ^ (2 * Q + 11) := by
    have hm := Nat.mul_le_mul hB_pow hK2_pow
    rw [← Nat.pow_add] at hm
    exact le_trans hm (Nat.pow_le_pow_right h2_pos (by omega))
  have h3100A : 3100 * (B * (K + 2)) ≤ 2 ^ (2 * Q + 23) := by
    have hm := Nat.mul_le_mul (by decide : 3100 ≤ 2 ^ 12) hA_pow
    rw [← Nat.pow_add] at hm
    exact le_trans hm (Nat.pow_le_pow_right h2_pos (by omega))
  have hSmax2_pow : Smax + 2 ≤ 2 ^ (Q + 2) := le_trans (by omega : Smax + 2 ≤ Q + 2) Nat.lt_two_pow_self.le
  have hMmax2_pow : Mmax + 2 ≤ 2 ^ (Q + 1) := by
    have hsum : Mmax + 2 ≤ 2 ^ Q + 2 ^ Q :=
      Nat.add_le_add (hMmax ▸ Nat.pow_le_pow_right h2_pos hE_Q) (Nat.pow_le_pow_right h2_pos hQ_1)
    rwa [← Nat.mul_two, ← Nat.pow_succ] at hsum
  have hmid_pow : (Mmax + 2) * ((wlen + 1) * ((Smax + 2) * (3100 * (B * (K + 2))))) ≤ 2 ^ (5 * Q + 26) := by
    have h3 := Nat.mul_le_mul hMmax2_pow
      (Nat.mul_le_mul (le_trans (Nat.le_of_lt hw_lt_2L) h2L_Q) (Nat.mul_le_mul hSmax2_pow h3100A))
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at h3
    exact le_trans h3 (Nat.pow_le_pow_right h2_pos (by omega))
  have hT_pow : Tmax ≤ 2 ^ (5 * Q + 26) :=
    le_trans (le_trans hTmax_50Q (Nat.mul_le_mul (by decide : 50 ≤ 2 ^ 6) hQ_pow))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right h2_pos (by omega))
  have h200A_pow : 200 * (B * (K + 2)) ≤ 2 ^ (5 * Q + 26) :=
    le_trans (Nat.mul_le_mul_right _ (by decide : 200 ≤ 3100))
      (le_trans h3100A (Nat.pow_le_pow_right h2_pos (by omega)))
  have hinner_pow : Tmax + (Mmax + 2) * ((wlen + 1) * ((Smax + 2) * (3100 * (B * (K + 2))))) +
      200 * (B * (K + 2)) ≤ 2 ^ (5 * Q + 28) := by
    have h3 : 3 * 2 ^ (5 * Q + 26) ≤ 2 ^ 2 * 2 ^ (5 * Q + 26) := Nat.mul_le_mul_right _ (by decide)
    rw [← Nat.pow_add] at h3
    exact le_trans (by omega : _ ≤ 3 * 2 ^ (5 * Q + 26)) (le_trans h3 (Nat.pow_le_pow_right h2_pos (by omega)))
  have htot_pow : (K + 2) * (Tmax + (Mmax + 2) * ((wlen + 1) * ((Smax + 2) * (3100 * (B * (K + 2))))) +
      200 * (B * (K + 2))) ≤ 2 ^ (6 * Q + 30) := by
    have hm := Nat.mul_le_mul hK2_pow hinner_pow
    rw [← Nat.pow_add] at hm
    exact le_trans hm (Nat.pow_le_pow_right h2_pos (by omega))
  refine le_trans htot_pow (Nat.pow_le_pow_right h2_pos ?_)
  have h6Q : 6 * Q = 48 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) := by
    rw [hQ]; calc 6 * (8 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2))
        = (6 * 8) * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) := by ac_rfl
      _ = 48 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2) := rfl
  rw [hC, Nat.add_mul, h6Q]
  exact Nat.add_le_add_left (le_trans (by decide) (Nat.mul_le_mul_left 40 h1_Lpow)) _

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
  exact bcMartingale_poly_time_bound_aux c d wlen K L C Smax E Mmax Tmax B
    (8 * (c + 1) * (c + 1) * (d + 2) * 2 ^ (2 * d + 2) * L ^ (2 * d + 2))
    (Nat.succ_pos _) hK_le_L hw_lt_2L rfl rfl rfl rfl rfl rfl rfl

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
      have := Nat.mul_le_mul_left (d + 1) (by omega : k + 1 ≤ L + 1); omega
    refine ⟨_, _, polySizeProg_evalBound c d k, Nat.mul_le_mul_left (d + 2) hSprog, ?_,
      hsk_le, by dsimp only [B]; omega, hcb_le, by dsimp only [B]; omega⟩
    have h1 : 16 * (Nat.size c + (d + 1) * (L + 1) + d + 20) ≤ Tmax :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [B]; omega
  obtain ⟨num, den, hden, hq_eq, heb⟩ := bcMartingaleProg_evalBound (polySizeProg c d)
    (fun n => c * (n + 1) ^ d) w B Tmax Mmax Smax hspec
    (by
      change (K + 1) * B + K + w.length + 40 ≤ B * (K + 2)
      have heq : B * (K + 2) = (K + 1) * B + B := by
        rw [Nat.mul_comm B, Nat.succ_mul]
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
