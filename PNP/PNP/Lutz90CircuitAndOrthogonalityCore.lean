/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Lutz90CategoryVsMeasureAndCircuitCore
import PNP.NearMaxCircuitAndLinearBounds

/-!
# Lutz (1990) Category ≠ Measure Orthogonality and Circuit-Size Abundance (`SIZE_B2`)

This module completes the core theorems of Jack H. Lutz (1990),
*"Category and Measure in Complexity Classes"*, *SIAM Journal on Computing* **19**(6):1100–1131
(`doi:10.1137/0219076`), building directly on the resource-bounded category engine in
`PNP.Lutz90ResourceCategoryAndBanachCore` and the pure-`ℚ` martingale and compositional `Bounded`
cost engine in `PNP.Lutz90CategoryVsMeasureAndCircuitCore`.

## Contents

1. **Flagship Theorem 3 — Category ≠ Measure Orthogonality (`M_zero` / `M_one`):**
   - `M_zero`: Cantor sequences containing infinitely many all-`false` length slices `n ≥ 1`.
   - `M_one := M_zeroᶜ`: sequences with at least one `true` bit on every sufficiently long slice.
   - `mOne_isMeager_p`: `M_one` is `p`-meager (via `linearSlicePad false`), so `M_zero` is `p`-comeager.
   - `mZero_isMeasureZero_p`: `M_zero` has `p`-measure zero (via a `p`-computable `logSumRat`
     martingale doubling capital on each `false` bit of slice `n`), so `M_one` has `p`-measure one.
   - `lutz90_meager_with_measure_one_and_vice_versa`: explicit partition of `{0,1}^ω` into
     `M_zero` (`p`-comeager, `p`-measure zero) and `M_one` (`p`-meager, `p`-measure one), each
     intersecting `E` non-trivially.
2. **Flagship Theorem 2B — Circuit-Size Abundance (`SIZE_B2` in `p_2`/`EXP` and `pspace`/`ESPACE`):**
   - Mixed-radix encoding of well-formed `NearMaxCircuitAndLinearBounds.B2Circuit`s of size `≤ G`
     into `[0, circuitCount n G)` with exact semantic fidelity (`exists_idx_of_hasB2Size`) and
     pure-`Nat` counting bound `circuitCount n G ≤ 2 ^ (2 ^ n - 2 ^ (n - 2))` whenever `n ≥ 6`
     and `G ≤ 2 ^ n / (8 * n)`.
   - Unified `ResExpr` circuit-enumeration engine (`evalB2Prog`, `aliveB2Prog`, `majVoteProg`,
     `sizeB2MartProg`) proving simultaneously:
     - `lutz90_poly_circuits_p2_meager_and_measure_zero`: for every fixed `k`,
       `SIZE_B2 (fun n => n ^ k)` is `p_2`-meager and `p_2`-measure zero (hence almost every
       language in `EXP` has superpolynomial `B_2` circuits on every fixed degree `k`).
     - `lutz90_subexp_circuits_pspace_meager_and_measure_zero` (Lutz 1990 Theorem 5.4): for every
       `c ≥ 8`, `SIZE_B2 (fun n => 2 ^ n / (c * n))` is `pspace`-meager and `pspace`-measure zero
       (hence almost every language in `ESPACE` requires `> 2 ^ n / (c * n)` `B_2` gates).
     - `lutz90_small_circuits_meager_and_measure_zero`: combined packaging.

## Scope Boundary

Proving that `SIZE_B2 (fun n => 2 ^ n / (c * n))` or nonuniform `P/poly` is `p_2`-meager or
`p_2`-measure zero in `EXP` would unconditionally imply `EXP ⊄ P/poly`, which remains open.
Accordingly, this module proves `SIZE_B2 (fun n => n ^ k)` (fixed `k`) at `p_2`/`EXP` and
`SIZE_B2 (fun n => 2 ^ n / (c * n))` (`c ≥ 8`) at `pspace`/`ESPACE`, matching Lutz (1990)
Theorem 5.4 exactly.
-/

set_option autoImplicit false

namespace PNP.Lutz90CircuitAndOrthogonalityCore

open PNP.Lutz90ResourceCategoryAndBanachCore
open PNP.Lutz90CategoryVsMeasureAndCircuitCore

/-- Linear `max`-splitting helper preventing exponential case explosion in `omega`. -/
private theorem max_add_le_iff {a b c d : Nat} :
    max a b + c ≤ d ↔ a + c ≤ d ∧ b + c ≤ d := by omega

/-- Helper: `4 * G ≤ G ^ 2 + 4` for every `G : Nat`. -/
private theorem four_mul_le_sq_add_four (G : Nat) : 4 * G ≤ G ^ 2 + 4 := by
  rcases Nat.lt_or_ge G 4 with h | h
  · have : G = 0 ∨ G = 1 ∨ G = 2 ∨ G = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · have := Nat.mul_le_mul_right G h; rw [Nat.pow_two]; clear * - this; omega

/-- Arithmetic helper for `Bounded.ite` time bounds of the form `a + 4*G + max (2^e * U) b + 1 ≤ 2^(e+1) * U + G^2`. -/
private theorem ite_time_pow_le {a b G e U : Nat} (ha : a + 5 ≤ 2 ^ e * U) (hb : b ≤ 2 ^ e * U) :
    (a + 4 * G) + max (2 ^ e * U) b + 1 ≤ 2 ^ (e + 1) * U + G ^ 2 := by
  have hgs := four_mul_le_sq_add_four G; have hmax : max (2 ^ e * U) b ≤ 2 ^ e * U := max_le (le_refl _) hb
  rw [Nat.pow_succ, Nat.mul_right_comm]; omega

/-- Arithmetic helper for `Bounded.ite` time bounds of the form `a + max b (2^e * U + X) + 1 ≤ 2^(e+1) * U + X`. -/
private theorem ite_time_pow_le_right {a b e U X : Nat} (ha : a + 1 ≤ 2 ^ e * U) (hb : b ≤ 2 ^ e * U) :
    a + max b (2 ^ e * U + X) + 1 ≤ 2 ^ (e + 1) * U + X := by
  have hmax : max b (2 ^ e * U + X) ≤ 2 ^ e * U + X := max_le (by omega) (le_refl _)
  rw [Nat.pow_succ, Nat.mul_right_comm]; omega

/-- Arithmetic helper bounding `a ≤ 2^e * U` via `a ≤ c * U`, `c ≤ 2^24`, and `24 ≤ e`, avoiding
evaluating large `2^e` literals inside `omega`. -/
private theorem le_two_pow_mul_of_ge16 {a c e U : Nat} (ha : a ≤ c * U) (hc : c ≤ 2 ^ 24) (he : 24 ≤ e) :
    a ≤ 2 ^ e * U :=
  Nat.le_trans ha (Nat.mul_le_mul_right U (Nat.le_trans hc (Nat.pow_le_pow_right (by decide) he)))

/-- Arithmetic helper `a + b ≤ 2 ^ (e + 1) * U` from `a ≤ 2 ^ e * U` and `b ≤ 2 ^ e * U`. -/
private theorem add_le_two_pow_succ_mul {a b e U : Nat} (ha : a ≤ 2 ^ e * U) (hb : b ≤ 2 ^ e * U) :
    a + b ≤ 2 ^ (e + 1) * U := by rw [Nat.pow_succ, Nat.mul_right_comm]; omega

/-- Arithmetic helper for two nested `Bounded.letIn` time bounds. -/
private theorem let2_time_le {a b c X Y Z : Nat} (h : X + (a + b + c + 2) ≤ Y) :
    a + (b + (X + Z + c) + 1) + 1 ≤ Y + Z := by omega

/-- Arithmetic helper for `Bounded.ite` space bounds `max s1 (max s2 s3) + 1 ≤ S`. -/
private theorem ite_space_le {s1 s2 s3 S : Nat} (h1 : s1 + 1 ≤ S) (h2 : s2 + 1 ≤ S) (h3 : s3 + 1 ≤ S) :
    max s1 (max s2 s3) + 1 ≤ S := by simp only [max_add_le_iff]; exact ⟨h1, by have := max_le h2 h3; omega⟩

private theorem nat_size_0 : (0 : Nat).size = 0 := by decide
private theorem nat_size_1 : (1 : Nat).size = 1 := by decide
private theorem nat_size_2 : (2 : Nat).size = 2 := by decide
private theorem nat_size_4 : (4 : Nat).size = 3 := by decide
private theorem nat_size_6 : (6 : Nat).size = 3 := by decide
private theorem nat_size_8 : (8 : Nat).size = 4 := by decide
private theorem nat_size_16 : (16 : Nat).size = 5 := by decide

private theorem mul_sq_coef (a b M : Nat) {u v : Nat} (hu : u ≤ a * M) (hv : v ≤ b * M) :
    u * v ≤ (a * b) * (M * M) :=
  Nat.le_trans (Nat.mul_le_mul hu hv) (Nat.le_of_eq (by ac_rfl))

private theorem sq_coef_le (a M : Nat) {u : Nat} (hu : u ≤ a * M) : u ^ 2 ≤ (a * a) * (M * M) := by
  rw [Nat.pow_two]; exact mul_sq_coef a a M hu hu

private theorem mul_le_pow3 {M : Nat} (hM : 1 ≤ M) : M * M ≤ M ^ 3 := by
  rw [Nat.pow_succ, Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hM

private theorem pow3_le_pow4 {M : Nat} (hM : 1 ≤ M) : M ^ 3 ≤ M ^ 4 := by
  rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hM

private theorem pow2_le_pow4 {M : Nat} (hM : 1 ≤ M) : M * M ≤ M ^ 4 :=
  Nat.le_trans (mul_le_pow3 hM) (pow3_le_pow4 hM)

private theorem nat_size_of_le_pow {x k : Nat} (h : x ≤ 2 ^ k) : x.size ≤ k + 1 :=
  Nat.size_le.mpr (Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)))

private theorem bTwoWPlusTwo {wI W M S : Nat} {env : List Val} (hw : env.getD wI (.nat 0) = .nat W)
    (hM : 4 ≤ M) (hW : W.size ≤ M) (h2W2 : (2 * W + 2).size ≤ M + 2) (hS : Val.envBitSize env + M + 5 ≤ S) :
    Bounded (.add (.mul (.constNat 2) (.var wI)) (.constNat 2)) env (.nat (2 * W + 2)) (16 * (M * M)) S := by
  have hM_pos : 1 ≤ M := by omega
  have hMM : M ≤ M * M := Nat.le_mul_of_pos_right M hM_pos; have h16M : 16 ≤ M * M := Nat.mul_le_mul hM hM
  have hsz2 := nat_size_2
  have h2W : (2 * W).size ≤ M + 2 := Nat.size_le.mpr (Nat.lt_of_le_of_lt (by omega : 2 * W ≤ 2 * W + 2)
    (Nat.lt_of_lt_of_le (Nat.lt_size_self (2 * W + 2)) (Nat.pow_le_pow_right (by decide) h2W2)))
  have hsq : (2 + W.size + 2) ^ 2 ≤ 9 * (M * M) := sq_coef_le 3 M (by clear * - hM hW; omega : _ ≤ 3 * M)
  have hm := Bounded.mul (Bounded.constNat 2 env) (Bounded.var (env := env) (k := wI) (v := .nat W) hw)
  exact (Bounded.add hm (Bounded.constNat 2 env)).mono
    (by simp only [Val.bitSize, hsz2]; clear * - hsq hMM h16M hW h2W2; omega)
    (by simp only [Val.bitSize, hsz2]; clear * - hS hW h2W h2W2 hM; omega)

private theorem bDivVarM {aI bI a b M S : Nat} {env : List Val}
    (ha : env.getD aI (.nat 0) = .nat a) (hb : env.getD bI (.nat 0) = .nat b)
    (hM : 2 ≤ M) (has : a.size ≤ M) (hbs : b.size ≤ M) (hds : (a / b).size ≤ M)
    (hS : Val.envBitSize env + M + 3 ≤ S) :
    Bounded (.div (.var aI) (.var bI)) env (.nat (a / b)) (16 * (M * M)) S := by
  have h2M : 2 * M ≤ M * M := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left M hM
  have h4M2 : 4 ≤ M * M := Nat.mul_le_mul hM hM
  have hsq : (a.size + b.size + 2) ^ 2 ≤ 9 * (M * M) := sq_coef_le 3 M (by clear * - hM has hbs; omega : _ ≤ 3 * M)
  exact (Bounded.div (Bounded.var (env := env) (k := aI) (v := .nat a) ha)
    (Bounded.var (env := env) (k := bI) (v := .nat b) hb)).mono
    (by simp only [Val.bitSize]; clear * - hsq h2M h4M2 has hbs; omega)
    (by simp only [Val.bitSize]; clear * - hS has hbs hds; omega)

private theorem bModVarM {aI bI a b M S : Nat} {env : List Val}
    (ha : env.getD aI (.nat 0) = .nat a) (hb : env.getD bI (.nat 0) = .nat b)
    (hM : 2 ≤ M) (has : a.size ≤ M) (hbs : b.size ≤ M) (hms : (a % b).size ≤ M)
    (hS : Val.envBitSize env + M + 3 ≤ S) :
    Bounded (.mod (.var aI) (.var bI)) env (.nat (a % b)) (16 * (M * M)) S := by
  have h2M : 2 * M ≤ M * M := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left M hM
  have h4M2 : 4 ≤ M * M := Nat.mul_le_mul hM hM
  have hsq : (a.size + b.size + 2) ^ 2 ≤ 9 * (M * M) := sq_coef_le 3 M (by clear * - hM has hbs; omega : _ ≤ 3 * M)
  exact (Bounded.mod (Bounded.var (env := env) (k := aI) (v := .nat a) ha)
    (Bounded.var (env := env) (k := bI) (v := .nat b) hb)).mono
    (by simp only [Val.bitSize]; clear * - hsq h2M h4M2 has hbs; omega)
    (by simp only [Val.bitSize]; clear * - hS has hbs hms; omega)

private theorem bBitAtModVar {wI aI bI a b M : Nat} {wires : Prefix} {env : List Val}
    (hw : env.getD wI (.nat 0) = .bits wires) (ha : env.getD aI (.nat 0) = .nat a)
    (hb : env.getD bI (.nat 0) = .nat b) (hM : 2 ≤ M) (hwl : wires.length ≤ M)
    (has : a.size ≤ M) (hbs : b.size ≤ M) (hms : (a % b).size ≤ M) (henv : Val.envBitSize env ≤ 18 * M) :
    Bounded (.bitAt (.var wI) (.mod (.var aI) (.var bI))) env (.bool (wires.getD (a % b) false))
      (24 * (M * M)) (26 * M) := by
  have hm := bModVarM ha hb hM has hbs hms (S := 24 * M) (by clear * - henv hM; omega)
  have h4M2 : 4 ≤ M * M := Nat.mul_le_mul hM hM; have h2M : 2 * M ≤ M * M := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left M hM
  exact (Bounded.bitAt (Bounded.var (env := env) (k := wI) (v := .bits wires) hw) hm).mono
    (by simp only [Val.bitSize]; clear * - h4M2 h2M hwl; omega)
    (by simp only [Val.bitSize]; clear * - henv hwl hM; omega)

/-! ## Section 1: Category ≠ Measure Orthogonality (`M_zero` / `M_one`) -/

/-- Cantor sequences containing infinitely many all-`false` length slices `n = k + 1 ≥ 1`. -/
def M_zero : Set CantorSeq :=
  { A | ∀ k₀ : Nat, ∃ k ≥ k₀, ∀ j < 2 ^ (k + 1), A (sliceStart (k + 1) + j) = false }

/-- Complement of `M_zero`: Cantor sequences having at least one `true` bit on every sufficiently
long slice `n = k + 1`. -/
def M_one : Set CantorSeq := M_zeroᶜ

/-- `M_one` is `p`-meager: the `p`-computable family `linearSlicePad false` forces an all-`false`
slice of length `(natToWord (i + |w| + 1)).length + 1 ≥ Nat.log 2 (i + 1) + 1`. -/
theorem mOne_isMeager_p : IsMeager .p M_one := by
  let Xseq : Nat → Set CantorSeq := fun i =>
    { A ∈ M_one | ∀ k ≥ Nat.log 2 (i + 1), ∃ j < 2 ^ (k + 1), A (sliceStart (k + 1) + j) = true }
  obtain ⟨hstrict, hfam⟩ := linearSlicePad_spec false
  refine ⟨linearSlicePad false, Xseq, hstrict, hfam, ?_, ?_⟩
  · intro A hA
    have hnot : ¬ ∀ k₀ : Nat, ∃ k ≥ k₀, ∀ j < 2 ^ (k + 1), A (sliceStart (k + 1) + j) = false := hA
    push Not at hnot
    rcases hnot with ⟨k₀, hk₀⟩
    refine ⟨2 ^ k₀, ⟨hA, fun k hk => ?_⟩⟩
    have hlog : k₀ ≤ Nat.log 2 (2 ^ k₀ + 1) := Nat.le_log_of_pow_le (by decide) (by omega)
    rcases hk₀ k (by omega) with ⟨j, hj, hne⟩; exact ⟨j, hj, by cases h : A (sliceStart (k + 1) + j) <;> simp_all⟩
  · intro i w A hA hExt
    have hls := linearSliceIndex_spec i w.length; set k := (natToWord (i + w.length + 1)).length
    have hk_ge : Nat.log 2 (i + 1) ≤ k := Nat.le_of_succ_le_succ hls.2.1
    rcases hA.2 k hk_ge with ⟨j, hj, htrue⟩
    have hfalse := linearSlicePad_slice_bits false i w hExt j hj; rw [htrue] at hfalse
    cases hfalse

/-- Component martingale numerator for `M_zero` on slice `n`: for `n ≥ 1`, doubles on every `false`
bit in slice `n` read so far and collapses to `0` on the first `true` bit. -/
def mZeroComp (n : Nat) (w : Prefix) : Nat :=
  if n = 0 then 1
  else (List.range (min (w.length - sliceStart n) (2 ^ n))).foldl
    (fun a j => if w.getD (sliceStart n + j) false then 0 else 2 * a) 1

/-- Inactivity of `mZeroComp`: while `w.length ≤ sliceStart n`, `mZeroComp n w = 1 = 2 ^ 0`. -/
private theorem mZeroComp_inact (n : Nat) (w : Prefix) (hw : w.length ≤ sliceStart n) :
    mZeroComp n w = 2 ^ (0 : Nat) := by
  dsimp only [mZeroComp]
  split_ifs
  · rfl
  · have hsub : w.length - sliceStart n = 0 := by omega
    simp [hsub]

/-- Helper: folding `mZeroComp` over prefixes agrees when `w` is extended past the slice window. -/
private theorem mZeroComp_fold_congr (n : Nat) (w : Prefix) (b : Bool) :
    ∀ (l : List Nat) (init : Nat), (∀ j ∈ l, sliceStart n + j < w.length) →
      l.foldl (fun a j => if (w ++ [b]).getD (sliceStart n + j) false then 0 else 2 * a) init =
      l.foldl (fun a j => if w.getD (sliceStart n + j) false then 0 else 2 * a) init := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons a as ih =>
    intro init hall; simp only [List.foldl_cons]
    have ha : sliceStart n + a < w.length := hall a (List.mem_cons_self ..)
    have hget : (w ++ [b]).getD (sliceStart n + a) false = w.getD (sliceStart n + a) false := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ ha,
        List.getElem_append_left ha]
    rw [hget]; exact ih _ (fun j hj => hall j (List.mem_cons_of_mem a hj))

/-- Exact conservation law for `mZeroComp`:
`2 * mZeroComp n w = mZeroComp n (w ++ [false]) + mZeroComp n (w ++ [true])`. -/
private theorem mZeroComp_cons (n : Nat) (w : Prefix) :
    2 * mZeroComp n w = mZeroComp n (w ++ [false]) + mZeroComp n (w ++ [true]) := by
  by_cases hn : n = 0
  · subst hn; simp [mZeroComp]
  · by_cases hlt : w.length < sliceStart n
    · have h0 := mZeroComp_inact n w (by omega)
      have h1 := mZeroComp_inact n (w ++ [false]) (by simp; omega)
      have h2 := mZeroComp_inact n (w ++ [true]) (by simp; omega); omega
    · by_cases hge : sliceStart n + 2 ^ n ≤ w.length
      · have hm0 : min (w.length - sliceStart n) (2 ^ n) = 2 ^ n := by omega
        have hm1 : min ((w ++ [false]).length - sliceStart n) (2 ^ n) = 2 ^ n := by simp; omega
        have hm2 : min ((w ++ [true]).length - sliceStart n) (2 ^ n) = 2 ^ n := by simp; omega
        have hc : ∀ b : Bool, mZeroComp n (w ++ [b]) = mZeroComp n w := by
          intro b; dsimp only [mZeroComp]; simp only [hn, ↓reduceIte, List.length_append, List.length_singleton]
          rw [show min (w.length + 1 - sliceStart n) (2 ^ n) = 2 ^ n by omega, hm0]
          exact mZeroComp_fold_congr n w b (List.range (2 ^ n)) 1 (fun j hj => by
            have := List.mem_range.mp hj; omega)
        rw [hc false, hc true]; omega
      · set r := w.length - sliceStart n
        have hr_lt : r < 2 ^ n := (by omega); have hm0 : min (w.length - sliceStart n) (2 ^ n) = r := (by omega)
        have hstep : ∀ b : Bool,
            mZeroComp n (w ++ [b]) = if b then 0 else 2 * mZeroComp n w := by
          intro b; dsimp only [mZeroComp]; simp only [hn, ↓reduceIte, List.length_append, List.length_singleton]
          rw [show min (w.length + 1 - sliceStart n) (2 ^ n) = r + 1 by omega, hm0,
            List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hcongr := mZeroComp_fold_congr n w b (List.range r) 1 (fun j hj => by
            have := List.mem_range.mp hj; omega)
          rw [hcongr]
          have hlast : (w ++ [b]).getD (sliceStart n + r) false = b := by
            have heq : sliceStart n + r = w.length := (by omega)
            rw [heq, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]; simp
          rw [hlast]
        rw [hstep false, hstep true]; simp

/-- Upper bound: `mZeroComp n w ≤ 2 ^ w.length`. -/
private theorem mZeroComp_le_pow (n : Nat) (w : Prefix) :
    mZeroComp n w ≤ 2 ^ w.length := by
  dsimp only [mZeroComp]
  split_ifs
  · exact Nat.one_le_two_pow
  · have hfold : ∀ k, (List.range k).foldl
        (fun a j => if w.getD (sliceStart n + j) false then 0 else 2 * a) 1 ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ, Nat.mul_comm]
        split_ifs <;> omega
    exact Nat.le_trans (hfold _) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Exact doubling on an all-`false` slice: if `n ≥ 1`, `sliceStart (n + 1) ≤ w.length`, and every
bit of `w` on slice `n` is `false`, then `mZeroComp n w = 2 ^ (2 ^ n)`. -/
private theorem mZeroComp_all_false {n : Nat} {w : Prefix} (hn : 1 ≤ n)
    (hlen : sliceStart (n + 1) ≤ w.length)
    (hall : ∀ j < 2 ^ n, w.getD (sliceStart n + j) false = false) :
    mZeroComp n w = 2 ^ (2 ^ n) := by
  have hne : n ≠ 0 := (by omega)
  have hmin : min (w.length - sliceStart n) (2 ^ n) = 2 ^ n := by
    dsimp only [sliceStart] at hlen ⊢; rw [Nat.pow_succ] at hlen; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
  dsimp only [mZeroComp]; simp only [hne, ↓reduceIte, hmin]; have hfold : ∀ k, k ≤ 2 ^ n →
      (List.range k).foldl (fun a j => if w.getD (sliceStart n + j) false then 0 else 2 * a) 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega), hall k (by omega)]
      simp [Nat.pow_succ, Nat.mul_comm]
  exact hfold (2 ^ n) (le_refl _)

/-- Inner loop body for `mZeroComp` inside `env = [j, a, cnt, rem, start, p, n, sumAcc, L, w]`. -/
private def mZeroInnerBody : ResExpr :=
  .ite (.bitAt (.var 9) (.add (.var 4) (.var 0))) (.constNat 0) (.mul (.constNat 2) (.var 1))

/-- Outer loop body for `mZeroMartProg` inside `env = [n, sumAcc, L, w]`. -/
private def mZeroOuterBody : ResExpr :=
  .letIn (.pow (.constNat 2) (.var 0))
    (.letIn (.sub (.var 0) (.constNat 1))
      (.letIn (.sub (.bitsLen (.var 5)) (.var 0))
        (.letIn (.ite (.ltNat (.var 0) (.var 2)) (.var 0) (.var 2))
          (.letIn (.ite (.eqNat (.var 4) (.constNat 0)) (.constNat 1)
              (.loop (.var 0) (.constNat 1) mZeroInnerBody))
            (.add (.var 6) (.mul (.var 0) (.pow (.constNat 2) (.sub (.var 7) (.var 5)))))))))

/-- `p`-computable `ResExpr` realizing the `logSumRat mZeroComp (fun _ => 0)` martingale. -/
private def mZeroMartProg : ResExpr :=
  .letIn (.log2 (.add (.bitsLen (.var 0)) (.constNat 1)))
    (.ratDivNat
      (.loop (.add (.var 0) (.constNat 1)) (.constNat 1) mZeroOuterBody)
      (.pow (.constNat 2) (.add (.var 0) (.constNat 1))))

/-- Helper: `foldl (a + f n) 1 = 1 + foldl (a + f n) 0`. -/
private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    l.foldl (fun a x => a + f x) c = c + l.foldl (fun a x => a + f x) 0 := by
  induction l generalizing c with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]; rw [ih (c + f x), ih (f x)]; omega

/-- Helper: inner loop `Bounded` specification for `mZeroComp n w`. -/
private theorem mZeroInner_bounded (w : Prefix) (n sumAcc : Nat)
    (hn : n ≤ Nat.log 2 (w.length + 1)) (hsum_le : sumAcc ≤ 2 ^ (2 * w.length + 2)) :
    let K := w.length + 1; let L := Nat.log 2 (w.length + 1); let p := 2 ^ n; let st := p - 1
    let rem := w.length - st; let cnt := min rem p
    let envCnt : List Val :=
      [Val.nat cnt, Val.nat rem, Val.nat st, Val.nat p, Val.nat n, Val.nat sumAcc, Val.nat L, Val.bits w]
    Bounded (.ite (.eqNat (.var 4) (.constNat 0)) (.constNat 1)
      (.loop (.var 0) (.constNat 1) mZeroInnerBody)) envCnt (.nat (mZeroComp n w))
      (80 * K ^ 3) (40 * K) := by
  intro K L p st rem cnt envCnt; have hK_pos : 1 ≤ K := Nat.succ_pos w.length
  have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K hK_pos; have hK23 : K * K ≤ K ^ 3 := mul_le_pow3 hK_pos
  have hK13 : K ≤ K ^ 3 := Nat.le_trans hK12 hK23; have h1_2 : 1 ≤ K * K := Nat.mul_pos hK_pos hK_pos
  have h1_3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hK_pos; have hsz0 := nat_size_0
  have hsz1 := nat_size_1; have hsz2 := nat_size_2
  have hL_le : L ≤ w.length := Nat.le_of_lt_succ (by
    have h1 : 2 ^ L ≤ w.length + 1 := Nat.pow_log_le_self 2 (by omega); have h2 : L < 2 ^ L := Nat.lt_two_pow_self
    omega)
  have hp_le : p ≤ w.length + 1 := Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) (Nat.pow_log_le_self 2 (by omega))
  have hcnt_le : cnt ≤ w.length := Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _)
  have hsz_n : n.size ≤ K := Nat.le_trans (nat_size_le_self n) (by omega)
  have hsz_L : L.size ≤ K := Nat.le_trans (nat_size_le_self L) (by omega)
  have hsz_p : p.size ≤ K := Nat.le_trans (nat_size_le_self p) hp_le
  have hsz_st : st.size ≤ K := Nat.le_trans (nat_size_le_self st) (by omega)
  have hsz_rem : rem.size ≤ K := Nat.le_trans (nat_size_le_self rem) (by omega)
  have hsz_cnt : cnt.size ≤ K := Nat.le_trans (nat_size_le_self cnt) (by omega)
  have hsz_sum : sumAcc.size ≤ 2 * w.length + 3 := nat_size_of_le_pow hsum_le
  have henvCnt : Val.envBitSize envCnt ≤ 9 * K + 9 := by
    simp only [envCnt, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
  have hcond : Bounded (.eqNat (.var 4) (.constNat 0)) envCnt (.bool (decide (n = 0))) (4 * K + 6) (20 * K) :=
    (Bounded.eqNat (Bounded.var (env := envCnt) (k := 4) (v := .nat n) rfl) (Bounded.constNat 0 envCnt)).mono
      (by simp only [Val.bitSize, hsz0]; omega) (by simp only [Val.bitSize, hsz0]; omega)
  refine (Bounded.ite hcond (v := .nat (mZeroComp n w))
    (tt := 4) (st := 20 * K) (te := 64 * K ^ 3) (se := 36 * K) (fun h0 => ?_) (fun h0 => ?_)).mono
    (by omega) (by omega)
  · have hn0 : n = 0 := by simpa using h0
    have hmc : mZeroComp n w = 1 := by simp [mZeroComp, hn0]
    rw [hmc]; exact (Bounded.constNat 1 envCnt).mono (by simp only [hsz1]; omega) (by simp only [hsz1]; omega)
  · have hne : n ≠ 0 := by intro h; simp [h] at h0
    have hmc : mZeroComp n w = (List.range cnt).foldl
        (fun a j => if w.getD (st + j) false then 0 else 2 * a) 1 := by
      simp [mZeroComp, hne, cnt, rem, st, p, sliceStart]
    rw [hmc]
    have hcnB : Bounded (.var 0) envCnt (.nat cnt) (2 * K) (20 * K) :=
      (Bounded.var (env := envCnt) (k := 0) (v := .nat cnt) rfl).mono
        (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
    have hiB : Bounded (.constNat 1) envCnt (.nat 1) 4 (20 * K) :=
      (Bounded.constNat 1 envCnt).mono (by simp only [hsz1]; omega) (by simp only [hsz1]; omega)
    have hloop := Bounded.loop (α := Nat) Val.nat
      (fun j a => if w.getD (st + j) false then 0 else 2 * a)
      (fun j a => a ≤ 2 ^ j) (56 * (K * K) - 1) (32 * K) hcnB hiB (by decide) (by omega)
      (by simp only [Val.bitSize, hsz1]; omega) (fun j a hj ha => by
        have hsz_j : j.size ≤ K := Nat.le_trans (nat_size_le_self j) (by omega)
        have hsz_a : a.size ≤ K := Nat.size_le.mpr (Nat.lt_of_le_of_lt ha (Nat.pow_lt_pow_right (by decide) (by omega)))
        have hnext : (if w.getD (st + j) false then 0 else 2 * a) ≤ 2 ^ (j + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]; split_ifs <;> omega
        have hsz_2a : (2 * a).size ≤ K + 1 :=
          Nat.size_le.mpr (Nat.lt_of_le_of_lt (by rw [Nat.pow_succ, Nat.mul_comm] at *; omega : 2 * a ≤ 2 ^ (j + 1))
            (Nat.pow_lt_pow_right (by decide) (by omega)))
        have hsz_next : (if w.getD (st + j) false then 0 else 2 * a).size ≤ K + 1 := by
          split_ifs
          · simp only [hsz0]; omega
          · omega
        have hsz_sj : (st + j).size ≤ 2 * K := Nat.le_trans (nat_size_le_self _) (by omega)
        let envJ : List Val := Val.nat j :: Val.nat a :: envCnt
        have henvJ : Val.envBitSize envJ ≤ 11 * K + 11 := by simp only [envJ, Val.envBitSize, Val.bitSize]; omega
        have haddSJ : Bounded (.add (.var 4) (.var 0)) envJ (.nat (st + j)) (12 * K) (26 * K) :=
          (Bounded.add (Bounded.var (env := envJ) (k := 4) (v := .nat st) rfl)
            (Bounded.var (env := envJ) (k := 0) (v := .nat j) rfl)).mono
            (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
        have hbit : Bounded (.bitAt (.var 9) (.add (.var 4) (.var 0))) envJ
            (.bool (w.getD (st + j) false)) (18 * K) (28 * K) :=
          (Bounded.bitAt (Bounded.var (env := envJ) (k := 9) (v := .bits w) rfl) haddSJ).mono
            (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
        have hmul2 : (2 + a.size + 2) ^ 2 ≤ 25 * (K * K) := sq_coef_le 5 K (by omega : 2 + a.size + 2 ≤ 5 * K)
        have hbody : Bounded mZeroInnerBody envJ (.nat (if w.getD (st + j) false then 0 else 2 * a))
            (56 * (K * K) - 1) (32 * K) := by
          refine (Bounded.ite hbit (v := .nat (if w.getD (st + j) false then 0 else 2 * a))
            (tt := 4) (st := 28 * K) (te := 32 * (K * K)) (se := 28 * K) (fun hb => ?_) (fun hb => ?_)).mono
            (by omega) (by omega)
          · simp only [hb, ↓reduceIte]
            exact (Bounded.constNat 0 envJ).mono (by simp only [hsz0]; omega) (by simp only [hsz0]; omega)
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            exact (Bounded.mul (Bounded.constNat 2 envJ) (Bounded.var (env := envJ) (k := 1) (v := .nat a) rfl)).mono
              (by simp only [Val.bitSize, hsz2]; omega) (by simp only [Val.bitSize, hsz2]; omega)
        exact ⟨hnext, hbody, by simp only [Val.bitSize]; omega⟩)
    have hcmul : cnt * (56 * (K * K) - 1 + 1) ≤ 56 * K ^ 3 := by
      have : 56 * (K * K) - 1 + 1 = 56 * (K * K) := (by omega); rw [this]
      calc cnt * (56 * (K * K)) ≤ K * (56 * (K * K)) := Nat.mul_le_mul_right _ (by omega)
        _ = 56 * K ^ 3 := by rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
    exact hloop.mono (by omega) (by omega)

/-- Helper: `Bounded` specification for `mZeroMartProg`, establishing `p`-computability. -/
private theorem mZeroMartProg_bounded (w : Prefix) :
    let dM : Martingale := mkLogTruncSumMartingale mZeroComp (fun _ => 0) mZeroComp_cons mZeroComp_inact
    Bounded mZeroMartProg [Val.bits w] (.rat (dM.d w))
      (2048 * (w.length + 1) ^ 5) (2048 * (w.length + 1) ^ 5) := by
  intro dM; set K := w.length + 1; set L := Nat.log 2 (w.length + 1); let envW : List Val := [Val.bits w]
  let envL : List Val := [Val.nat L, Val.bits w]; have hK_pos : 1 ≤ K := Nat.succ_pos w.length
  have hK_pow : ∀ a b, a ≤ b → K ^ a ≤ K ^ b := fun a b hab => Nat.pow_le_pow_right hK_pos hab
  have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K hK_pos; have hK23 : K * K ≤ K ^ 3 := mul_le_pow3 hK_pos
  have hK13 : K ≤ K ^ 3 := Nat.le_trans hK12 hK23; have h1_2 : 1 ≤ K * K := Nat.mul_pos hK_pos hK_pos
  have h1_3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hK_pos; have h1_4 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK_pos
  have h1_5 : 1 ≤ K ^ 5 := Nat.one_le_pow _ _ hK_pos; have hK15 : K ≤ K ^ 5 := by simpa using hK_pow 1 5 (by decide)
  have hK25 : K * K ≤ K ^ 5 := by rw [← Nat.pow_two]; exact hK_pow 2 5 (by decide)
  have hK45 : K ^ 4 ≤ K ^ 5 := hK_pow 4 5 (by decide); have hsz1 := nat_size_1; have hsz2 := nat_size_2
  have hL_le : L ≤ w.length := Nat.le_of_lt_succ (by
    have h1 : 2 ^ L ≤ w.length + 1 := Nat.pow_log_le_self 2 (by omega); have h2 : L < 2 ^ L := Nat.lt_two_pow_self
    omega)
  have hsz_wl : w.length.size ≤ w.length := nat_size_le_self w.length
  have hsz_wl1 : (w.length + 1).size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
  have hsz_K : K.size ≤ K := nat_size_le_self K; have hsz_L : L.size ≤ K := Nat.le_trans (nat_size_le_self L) (by omega)
  have hsz_L1 : (L + 1).size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
  have henvW : Val.envBitSize envW = K := by simp [envW, Val.envBitSize, Val.bitSize, K]
  have henvL : Val.envBitSize envL ≤ 2 * K + 1 := by simp [envL, Val.envBitSize, Val.bitSize, K]; omega
  have hpow2L : 2 ^ (2 * w.length + 1) + 1 ≤ 2 ^ (2 * w.length + 2) := by
    have : 1 ≤ 2 ^ (2 * w.length + 1) := Nat.one_le_two_pow
    rw [show 2 * w.length + 2 = (2 * w.length + 1) + 1 by omega, Nat.pow_succ]; omega
  have hL_expr : Bounded (.log2 (.add (.bitsLen (.var 0)) (.constNat 1))) envW (.nat L) (16 * K) (16 * K) := by
    have hlen := (Bounded.bitsLen (Bounded.var (env := envW) (k := 0) (v := .bits w) rfl)).mono
      (by simp only [Val.bitSize]; omega : _ ≤ 2 * K + 2) (by simp only [Val.bitSize]; omega : _ ≤ 4 * K)
    have hadd := (Bounded.add hlen (Bounded.constNat 1 envW)).mono
      (by simp only [hsz1]; omega : _ ≤ 4 * K + 8) (by simp only [hsz1]; omega : _ ≤ 8 * K)
    have hsz_log : (Nat.log 2 (w.length + 1)).size ≤ K := hsz_L; exact (Bounded.log2 hadd).mono (by omega) (by omega)
  have hnO : Bounded (.add (.var 0) (.constNat 1)) envL (.nat (L + 1)) (4 * K + 6) (12 * K) :=
    (Bounded.add (Bounded.var (env := envL) (k := 0) (v := .nat L) rfl) (Bounded.constNat 1 envL)).mono
      (by simp only [Val.bitSize, hsz1]; omega) (by simp only [Val.bitSize, hsz1]; omega)
  have hiO : Bounded (.constNat 1) envL (.nat 1) 4 (12 * K) :=
    (Bounded.constNat 1 envL).mono (by simp only [hsz1]; omega) (by simp only [hsz1]; omega)
  have hOuter := Bounded.loop (α := Nat) Val.nat (fun n a => a + mZeroComp n w * 2 ^ (L - n))
    (fun k a => a + 2 ^ (w.length + L + 1 - k) ≤ 2 ^ (w.length + L + 1) + 1) (256 * K ^ 3 - 1) (80 * K)
    hnO hiO (by rw [Nat.sub_zero, Nat.add_comm]) (by omega) (by simp only [Val.bitSize, hsz1]; omega)
    (fun n sumAcc hn hinv => by
      have hn_le : n ≤ L := (by omega)
      have hsum_le : sumAcc ≤ 2 ^ (2 * w.length + 2) := by
        have h1 : 2 ^ (w.length + L + 1) + 1 ≤ 2 ^ (2 * w.length + 1) + 1 :=
          Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hinv (Nat.le_trans h1 hpow2L))
      have hm_le : mZeroComp n w ≤ 2 ^ w.length := mZeroComp_le_pow n w
      have hterm_le : mZeroComp n w * 2 ^ (L - n) ≤ 2 ^ (w.length + L - n) := by
        calc _ ≤ 2 ^ w.length * 2 ^ (L - n) := Nat.mul_le_mul_right _ hm_le
          _ = 2 ^ (w.length + L - n) := by rw [← Nat.pow_add]; congr 1; omega
      have hnext_inv : sumAcc + mZeroComp n w * 2 ^ (L - n) + 2 ^ (w.length + L + 1 - (n + 1)) ≤
          2 ^ (w.length + L + 1) + 1 := by
        have hpow : 2 ^ (w.length + L + 1 - n) = 2 * 2 ^ (w.length + L - n) := by
          rw [show w.length + L + 1 - n = (w.length + L - n) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [show w.length + L + 1 - (n + 1) = w.length + L - n by omega]; omega
      have hnext_le : sumAcc + mZeroComp n w * 2 ^ (L - n) ≤ 2 ^ (2 * w.length + 2) := by
        have h1 : 2 ^ (w.length + L + 1) + 1 ≤ 2 ^ (2 * w.length + 1) + 1 :=
          Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hnext_inv (Nat.le_trans h1 hpow2L))
      set p := 2 ^ n; set st := p - 1; set rem := w.length - st; set cnt := min rem p
      have hp_le : p ≤ K := Nat.le_trans (Nat.pow_le_pow_right (by decide) hn_le) (Nat.pow_log_le_self 2 (by omega))
      have hsz_n : n.size ≤ K := Nat.le_trans (nat_size_le_self n) (by omega)
      have hsz_p : p.size ≤ K := Nat.le_trans (nat_size_le_self p) hp_le; have hsz_2n : (2 ^ n).size ≤ K := hsz_p
      have hsz_st : st.size ≤ K := Nat.le_trans (nat_size_le_self st) (by omega)
      have hsz_p1 : (p - 1).size ≤ K := hsz_st
      have hsz_rem : rem.size ≤ K := Nat.le_trans (nat_size_le_self rem) (by omega)
      have hsz_rem' : (w.length - st).size ≤ K := hsz_rem
      have hsz_cnt : cnt.size ≤ K := Nat.le_trans (nat_size_le_self cnt) (Nat.le_trans (Nat.min_le_left _ _) (by omega))
      have hsz_sum : sumAcc.size ≤ 2 * w.length + 3 := nat_size_of_le_pow hsum_le
      have hsz_mc : (mZeroComp n w).size ≤ K :=
        Nat.size_le.mpr (Nat.lt_of_le_of_lt hm_le (Nat.pow_lt_pow_right (by decide) (by omega)))
      have hsz_sub : (L - n).size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
      have hsz_pow : (2 ^ (L - n)).size ≤ K := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
      have hsz_term : (mZeroComp n w * 2 ^ (L - n)).size ≤ 2 * w.length + 1 :=
        Nat.size_le.mpr (Nat.lt_of_le_of_lt hterm_le (Nat.pow_lt_pow_right (by decide) (by omega)))
      have hsz_next : (sumAcc + mZeroComp n w * 2 ^ (L - n)).size ≤ 2 * w.length + 3 := nat_size_of_le_pow hnext_le
      let envN : List Val := [Val.nat n, Val.nat sumAcc, Val.nat L, Val.bits w]
      let envP : List Val := Val.nat p :: envN; let envSt : List Val := Val.nat st :: envP
      let envRem : List Val := Val.nat rem :: envSt; let envCnt : List Val := Val.nat cnt :: envRem
      let envC : List Val := Val.nat (mZeroComp n w) :: envCnt
      have henvN : Val.envBitSize envN ≤ 5 * K + 5 := by
        simp only [envN, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
      have henvP : Val.envBitSize envP ≤ 6 * K + 6 := by simp only [envP, Val.envBitSize, Val.bitSize]; omega
      have henvSt : Val.envBitSize envSt ≤ 7 * K + 7 := by simp only [envSt, Val.envBitSize, Val.bitSize]; omega
      have henvRem : Val.envBitSize envRem ≤ 8 * K + 8 := by simp only [envRem, Val.envBitSize, Val.bitSize]; omega
      have henvCnt : Val.envBitSize envCnt ≤ 9 * K + 9 := by simp only [envCnt, Val.envBitSize, Val.bitSize]; omega
      have henvC : Val.envBitSize envC ≤ 10 * K + 10 := by simp only [envC, Val.envBitSize, Val.bitSize]; omega
      have hB_p : Bounded (.pow (.constNat 2) (.var 0)) envN (.nat p) (16 * (K * K)) (16 * K) :=
        (Bounded.pow (Bounded.constNat 2 envN) (Bounded.var (env := envN) (k := 0) (v := .nat n) rfl)).mono
          (by have hm : (n + 1) * ((2 ^ n).size + 2) ≤ (1 * 3) * (K * K) := mul_sq_coef 1 3 K (by omega) (by omega)
              simp only [Val.bitSize, hsz2]; omega) (by simp only [Val.bitSize, hsz2]; omega)
      have hB_st : Bounded (.sub (.var 0) (.constNat 1)) envP (.nat st) (12 * K) (18 * K) :=
        (Bounded.sub (Bounded.var (env := envP) (k := 0) (v := .nat p) rfl) (Bounded.constNat 1 envP)).mono
          (by simp only [Val.bitSize, hsz1]; omega) (by simp only [Val.bitSize, hsz1]; omega)
      have hB_len : Bounded (.bitsLen (.var 5)) envSt (.nat w.length) (4 * K) (20 * K) :=
        (Bounded.bitsLen (Bounded.var (env := envSt) (k := 5) (v := .bits w) rfl)).mono
          (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
      have hB_rem : Bounded (.sub (.bitsLen (.var 5)) (.var 0)) envSt (.nat rem) (14 * K) (22 * K) :=
        (Bounded.sub hB_len (Bounded.var (env := envSt) (k := 0) (v := .nat st) rfl)).mono
          (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
      have hB_lt : Bounded (.ltNat (.var 0) (.var 2)) envRem (.bool (decide (rem < p))) (14 * K) (24 * K) :=
        (Bounded.ltNat (Bounded.var (env := envRem) (k := 0) (v := .nat rem) rfl)
          (Bounded.var (env := envRem) (k := 2) (v := .nat p) rfl)).mono
          (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
      have hB_cnt : Bounded (.ite (.ltNat (.var 0) (.var 2)) (.var 0) (.var 2)) envRem
          (.nat cnt) (20 * K) (26 * K) := by
        refine (Bounded.ite hB_lt (v := .nat cnt) (tt := 4 * K) (st := 24 * K) (te := 4 * K) (se := 24 * K)
          (fun hlt => ?_) (fun hlt => ?_)).mono (by omega) (by omega)
        · have h1 : rem < p := by simpa using hlt
          rw [show cnt = rem by dsimp only [cnt]; omega]
          exact (Bounded.var (env := envRem) (k := 0) (v := .nat rem) rfl).mono
            (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
        · have h1 : p ≤ rem := by
            have : ¬ rem < p := by intro h; simp [h] at hlt
            omega
          rw [show cnt = p by dsimp only [cnt]; omega]
          exact (Bounded.var (env := envRem) (k := 2) (v := .nat p) rfl).mono
            (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
      have hB_comp : Bounded (.ite (.eqNat (.var 4) (.constNat 0)) (.constNat 1)
          (.loop (.var 0) (.constNat 1) mZeroInnerBody)) envCnt (.nat (mZeroComp n w))
          (80 * K ^ 3) (40 * K) := mZeroInner_bounded w n sumAcc hn_le hsum_le
      have hB_sub : Bounded (.sub (.var 7) (.var 5)) envC (.nat (L - n)) (14 * K) (26 * K) :=
        (Bounded.sub (Bounded.var (env := envC) (k := 7) (v := .nat L) rfl)
          (Bounded.var (env := envC) (k := 5) (v := .nat n) rfl)).mono
          (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
      have hB_pow : Bounded (.pow (.constNat 2) (.sub (.var 7) (.var 5))) envC (.nat (2 ^ (L - n)))
          (24 * (K * K)) (28 * K) :=
        (Bounded.pow (Bounded.constNat 2 envC) hB_sub).mono
          (by have hm : (L - n + 1) * ((2 ^ (L - n)).size + 2) ≤ (1 * 3) * (K * K) :=
                mul_sq_coef 1 3 K (by omega) (by omega)
              simp only [hsz2]; omega) (by simp only [hsz2]; omega)
      have hB_mul : Bounded (.mul (.var 0) (.pow (.constNat 2) (.sub (.var 7) (.var 5)))) envC
          (.nat (mZeroComp n w * 2 ^ (L - n))) (48 * (K * K)) (32 * K) :=
        (Bounded.mul (Bounded.var (env := envC) (k := 0) (v := .nat (mZeroComp n w)) rfl) hB_pow).mono
          (by have hsq : ((mZeroComp n w).size + (2 ^ (L - n)).size + 2) ^ 2 ≤ 16 * (K * K) :=
                sq_coef_le 4 K (by omega : _ ≤ 4 * K)
              simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
      have hB_add : Bounded (.add (.var 6) (.mul (.var 0) (.pow (.constNat 2) (.sub (.var 7) (.var 5))))) envC
          (.nat (sumAcc + mZeroComp n w * 2 ^ (L - n))) (64 * (K * K)) (36 * K) :=
        (Bounded.add (Bounded.var (env := envC) (k := 6) (v := .nat sumAcc) rfl) hB_mul).mono
          (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
      have hbody : Bounded mZeroOuterBody envN (.nat (sumAcc + mZeroComp n w * 2 ^ (L - n)))
          (256 * K ^ 3 - 1) (80 * K) :=
        (Bounded.letIn hB_p (Bounded.letIn hB_st (Bounded.letIn hB_rem (Bounded.letIn hB_cnt
          (Bounded.letIn hB_comp hB_add))))).mono (by clear * - hK_pos hK12 hK23 hK13 h1_3; omega)
          (by simp only [Nat.add_assoc, max_add_le_iff]; clear * - hK_pos; repeat' apply And.intro <;> omega)
      exact ⟨hnext_inv, hbody, by simp only [Val.bitSize]; omega⟩)
  set num := (List.range (L + 1)).foldl (fun a n => a + mZeroComp n w * 2 ^ (L - n)) 1
  have hnum_le : num ≤ 2 ^ (2 * w.length + 2) := by
    have hfold : ∀ rem k a, k + rem = L + 1 → a + 2 ^ (w.length + L + 1 - k) ≤ 2 ^ (w.length + L + 1) + 1 →
        (List.range rem).foldl (fun acc r => acc + mZeroComp (k + r) w * 2 ^ (L - (k + r))) a ≤
          2 ^ (2 * w.length + 2) := by
      intro rem; induction rem with
      | zero =>
        intro k a _ ha
        have h1 : 2 ^ (w.length + L + 1) + 1 ≤ 2 ^ (2 * w.length + 1) + 1 :=
          Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
        exact Nat.le_trans (Nat.le_add_right a _) (Nat.le_trans ha (Nat.le_trans h1 hpow2L))
      | succ r ih =>
        intro k a hsum ha; rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]; simp only [Nat.add_zero]
        have ht : mZeroComp k w * 2 ^ (L - k) ≤ 2 ^ (w.length + L - k) := by
          calc _ ≤ 2 ^ w.length * 2 ^ (L - k) := Nat.mul_le_mul_right _ (mZeroComp_le_pow k w)
            _ = 2 ^ (w.length + L - k) := by rw [← Nat.pow_add]; congr 1; omega
        have hp : 2 ^ (w.length + L + 1 - k) = 2 * 2 ^ (w.length + L - k) := by
          rw [show w.length + L + 1 - k = (w.length + L - k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have hcongr : (List.range r).foldl (fun acc x => acc + mZeroComp (k + (x + 1)) w * 2 ^ (L - (k + (x + 1))))
            (a + mZeroComp k w * 2 ^ (L - k)) =
            (List.range r).foldl (fun acc x => acc + mZeroComp (k + 1 + x) w * 2 ^ (L - (k + 1 + x)))
            (a + mZeroComp k w * 2 ^ (L - k)) := by
          congr 1; funext acc x; rw [show k + (x + 1) = k + 1 + x by omega]
        rw [hcongr]
        exact ih (k + 1) _ (by omega) (by rw [show w.length + L + 1 - (k + 1) = w.length + L - k by omega]; omega)
    simpa [num] using hfold (L + 1) 0 1 (by omega) (by rw [Nat.sub_zero, Nat.add_comm])
  have hsz_num : num.size ≤ 2 * w.length + 3 := nat_size_of_le_pow hnum_le
  have hsz_den : (2 ^ (L + 1)).size ≤ K + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  have hdenB : Bounded (.pow (.constNat 2) (.add (.var 0) (.constNat 1))) envL (.nat (2 ^ (L + 1)))
      (32 * (K * K)) (20 * K) :=
    (Bounded.pow (Bounded.constNat 2 envL) hnO).mono
      (by have hm : (L + 1 + 1) * ((2 ^ (L + 1)).size + 2) ≤ (2 * 4) * (K * K) :=
            mul_sq_coef 2 4 K (by omega) (by omega)
          simp only [hsz2]; omega) (by simp only [hsz2]; omega)
  have hOuter' : Bounded (.loop (.add (.var 0) (.constNat 1)) (.constNat 1) mZeroOuterBody) envL
      (.nat num) (272 * K ^ 4) (96 * K) := by
    have hLmul : (L + 1) * (256 * K ^ 3 - 1 + 1) ≤ 256 * K ^ 4 := by
      have : 256 * K ^ 3 - 1 + 1 = 256 * K ^ 3 := (by clear * - h1_3; omega); rw [this]
      calc (L + 1) * (256 * K ^ 3) ≤ K * (256 * K ^ 3) := Nat.mul_le_mul_right _ (by clear * - hL_le; omega)
        _ = 256 * K ^ 4 := by rw [Nat.pow_succ K 3]; ac_rfl
    have hK14 : K ≤ K ^ 4 := by simpa using hK_pow 1 4 (by decide)
    exact hOuter.mono (by clear * - hLmul hK14 h1_4; omega) (by clear * - hK_pos henvL; omega)
  have hdiv : Bounded (.ratDivNat (.loop (.add (.var 0) (.constNat 1)) (.constNat 1) mZeroOuterBody)
      (.pow (.constNat 2) (.add (.var 0) (.constNat 1)))) envL
      (.rat ((num : Rat) / ((2 ^ (L + 1) : Nat) : Rat))) (1024 * K ^ 5) (1024 * K ^ 5) :=
    (Bounded.ratDivNat (Nat.ne_of_gt Nat.one_le_two_pow) hOuter' hdenB).mono
      (by have hsq : (num.size + (2 ^ (L + 1)).size + 2) ^ 2 ≤ 64 * (K * K) :=
            sq_coef_le 8 K (by clear * - hsz_num hsz_den hK_pos; omega : _ ≤ 8 * K)
          clear * - hsq hK25 hK45 h1_2; omega) (by clear * - hsz_num hsz_den henvL hK_pos hK15 h1_5; omega)
  have hfull := (Bounded.letIn hL_expr hdiv).mono
    (by clear * - hK15 h1_5; omega : _ ≤ 2048 * K ^ 5) (by clear * - hK_pos hK15 h1_5; omega : _ ≤ 2048 * K ^ 5)
  have hdM_eq : dM.d w = (num : Rat) / ((2 ^ (L + 1) : Nat) : Rat) := by
    have hls := logSumRat_eq_div mZeroComp (fun _ => 0) w 0 (fun _ _ => le_refl 0); dsimp only at hls
    have hshift : num = 1 + (List.range (L + 1)).foldl (fun a n => a + mZeroComp n w * 2 ^ (L - n)) 0 :=
      foldl_add_shift _ _ 1
    simpa [dM, mkLogTruncSumMartingale, L, hshift] using hls
  rw [← hdM_eq] at hfull; exact hfull

/-- `M_zero` has `p`-measure zero via the `p`-computable `logSumRat mZeroComp` martingale. -/
theorem mZero_isMeasureZero_p : IsMeasureZero .p M_zero := by
  let dM : Martingale := mkLogTruncSumMartingale mZeroComp (fun _ => 0) mZeroComp_cons mZeroComp_inact
  refine ⟨dM, ⟨mZeroMartProg, 2048, 5, fun w => by
    obtain ⟨hv, ht, hs⟩ := mZeroMartProg_bounded w; exact ⟨hv, ht, hs⟩⟩, ?_⟩
  · intro A hA M
    rcases hA (max M 2) with ⟨k, hk, hall⟩; set n := k + 1; have hn3 : 3 ≤ n := (by omega)
    have h2n : 2 * n + 1 ≤ 2 ^ n := by
      have haux : ∀ m, 3 ≤ m → 2 * m + 1 ≤ 2 ^ m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ r hr ih => rw [Nat.pow_succ]; omega
      exact haux n hn3
    set w := charPrefix A (sliceStart (n + 1)); have hwl : w.length = sliceStart (n + 1) := charPrefix_length A _
    have hlog : Nat.log 2 (w.length + 1) = n + 1 := by
      rw [hwl]; dsimp only [sliceStart]; have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      rw [show 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) by omega, Nat.log_pow (by decide)]
    have hcomp : mZeroComp n w = 2 ^ (2 ^ n) := by
      apply mZeroComp_all_false (by omega) (by omega)
      intro j hj
      have hlt : sliceStart n + j < w.length := by
        rw [hwl]; dsimp only [sliceStart]; have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
      rw [List.getD_eq_getElem _ _ hlt, charPrefix_getElem]; exact hall j hj
    have hge := logSumRat_ge_component mZeroComp (fun _ => 0) (w := w) (n := n) (by omega)
    rw [hcomp, Nat.add_zero] at hge
    have hdom : M * 2 ^ (n + 1) ≤ 2 ^ (2 ^ n) := by
      have hMn : M ≤ 2 ^ n := Nat.le_trans (by omega : M ≤ n) (Nat.le_of_lt Nat.lt_two_pow_self)
      calc M * 2 ^ (n + 1) ≤ 2 ^ n * 2 ^ (n + 1) := Nat.mul_le_mul_right _ hMn
        _ = 2 ^ (2 * n + 1) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) h2n
    refine ⟨sliceStart (n + 1), ?_⟩
    have hpos : (0 : Rat) < ((2 ^ (n + 1) : Nat) : Rat) := Nat.cast_pos.mpr Nat.one_le_two_pow
    have hM : (M : Rat) ≤ ((2 ^ (2 ^ n) : Nat) : Rat) / ((2 ^ (n + 1) : Nat) : Rat) := by
      rw [le_div_iff₀ hpos]; exact_mod_cast hdom
    exact le_trans hM hge

/-- **Flagship Theorem 3 (`lutz90_meager_with_measure_one_and_vice_versa`):**
Category and measure are orthogonal in Lutz (1990): `{0,1}^ω` partitions into `M_zero`
(`p`-comeager yet `p`-measure zero) and `M_one` (`p`-meager yet `p`-measure one), and both
classes intersect `E` non-trivially. -/
theorem lutz90_meager_with_measure_one_and_vice_versa :
    (M_zero ∪ M_one = Set.univ ∧ M_zero ∩ M_one = ∅) ∧
    (IsMeasureZero .p M_zero ∧ IsComeager .p M_zero) ∧
    (IsMeager .p M_one ∧ IsMeasureOne .p M_one) ∧
    (∃ A ∈ M_zero, InE A) ∧ (∃ B ∈ M_one, InE B) := by
  refine ⟨⟨Set.union_compl_self M_zero, Set.inter_compl_self M_zero⟩,
    ⟨mZero_isMeasureZero_p, mOne_isMeager_p⟩,
    ⟨mOne_isMeager_p, by dsimp only [IsMeasureOne, M_one]; rw [compl_compl]; exact mZero_isMeasureZero_p⟩,
    ?_, ?_⟩
  · refine ⟨fun _ => false, fun k₀ => ⟨k₀, le_refl _, fun _ _ => rfl⟩, .constBool false, 1, 1, fun x =>
      ⟨rfl, by simp [evalTime, evalExpr]; exact Nat.one_le_two_pow⟩⟩
  · refine ⟨fun _ => true, (fun h => by rcases h 0 with ⟨k, _, hk⟩; cases hk 0 Nat.one_le_two_pow),
      .constBool true, 1, 1, fun x => ⟨rfl, by simp [evalTime, evalExpr]; exact Nat.one_le_two_pow⟩⟩

/-! ## Section 2: `SIZE_B2` Circuit-Size Abundance (`p_2`/`EXP` and `pspace`/`ESPACE`) -/

/-- The class of Cantor sequences whose corresponding language `langOfSeq A` admits `B_2` circuits
of size `≤ s n` for all sufficiently large input lengths `n`. -/
def SIZE_B2 (s : Nat → Nat) : Set CantorSeq :=
  { A | ∃ N₀ : Nat, ∀ n ≥ N₀, NearMaxCircuitAndLinearBounds.HasB2Size (langOfSeq A) n (s n) }

/-- Exact mixed-radix code space size for `n`-input `B_2` circuits with `G` gates:
`(2 * (n + G) + 2) * (16 * (n + G) * (n + G)) ^ G`. -/
def circuitCount (n G : Nat) : Nat :=
  (2 * (n + G) + 2) * (16 * (n + G) * (n + G)) ^ G

/-- Encode a binary Boolean operation `op : B2Op` as a 4-bit natural number `< 16`. -/
def encodeB2Op (op : NearMaxCircuitAndLinearBounds.B2Op) : Nat :=
  (if op.f00 then 1 else 0) + (if op.f01 then 2 else 0) +
  (if op.f10 then 4 else 0) + (if op.f11 then 8 else 0)

/-- Evaluate an encoded 4-bit `B_2` operation `opCode` on inputs `(a, b)`. -/
def evalB2OpCode (opCode : Nat) (a b : Bool) : Bool :=
  let shift := if a then (if b then 8 else 4) else (if b then 2 else 1)
  decide ((opCode / shift) % 2 = 1)

/-- `encodeB2Op op < 16` for every `B2Op`. -/
private theorem encodeB2Op_lt (op : NearMaxCircuitAndLinearBounds.B2Op) :
    encodeB2Op op < 16 := by
  rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exact round-trip fidelity of `evalB2OpCode (encodeB2Op op)`. -/
private theorem evalB2OpCode_encode (op : NearMaxCircuitAndLinearBounds.B2Op) (a b : Bool) :
    evalB2OpCode (encodeB2Op op) a b = op.eval a b := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;> decide

/-- Encode a `B2Out` into `[0, 2 * W + 2)` when `o.valid W = true`. -/
def encodeB2Out : NearMaxCircuitAndLinearBounds.B2Out → Nat
  | .const false => 0
  | .const true => 1
  | .wire idx false => 2 + 2 * idx
  | .wire idx true => 2 + 2 * idx + 1

/-- Evaluate an encoded `B2Out` over the wire-value prefix `wires`. -/
def evalB2OutCode (oCode : Nat) (wires : Prefix) : Bool :=
  if oCode = 0 then false
  else if oCode = 1 then true
  else
    let b := wires.getD ((oCode - 2) / 2) false
    if (oCode - 2) % 2 = 1 then !b else b

/-- `encodeB2Out o < 2 * W + 2` whenever `o.valid W = true`. -/
private theorem encodeB2Out_lt {W : Nat} {o : NearMaxCircuitAndLinearBounds.B2Out}
    (hv : o.valid W = true) : encodeB2Out o < 2 * W + 2 := by
  cases o with
  | const b => cases b <;> simp [encodeB2Out]
  | wire idx neg =>
    simp only [NearMaxCircuitAndLinearBounds.B2Out.valid, decide_eq_true_eq] at hv
    cases neg <;> simp [encodeB2Out] <;> omega

/-- `OracleCircuit.lookup` agrees with `List.getD _ _ false`. -/
private theorem lookup_eq_getD (ws : Prefix) (k : Nat) :
    OracleCircuit.lookup ws k = ws.getD k false := by simp [OracleCircuit.lookup, List.getD_eq_getElem?_getD]

/-- Exact round-trip fidelity of `evalB2OutCode (encodeB2Out o)`. -/
private theorem evalB2OutCode_encode (o : NearMaxCircuitAndLinearBounds.B2Out) (wires : Prefix) :
    evalB2OutCode (encodeB2Out o) wires = o.eval wires := by
  cases o with
  | const b => cases b <;> rfl
  | wire idx neg =>
    cases neg <;> simp only [encodeB2Out, evalB2OutCode, NearMaxCircuitAndLinearBounds.B2Out.eval,
      lookup_eq_getD]
    · have hne0 : 2 + 2 * idx ≠ 0 := by omega
      have hne1 : 2 + 2 * idx ≠ 1 := (by omega)
      simp only [hne0, hne1, ↓reduceIte, show 2 + 2 * idx - 2 = 2 * idx by omega,
        show 2 * idx / 2 = idx by omega, show 2 * idx % 2 = 0 by omega,
        show (0 : Nat) ≠ 1 by decide, Bool.xor_false]
    · have hne0 : 2 + 2 * idx + 1 ≠ 0 := by omega
      have hne1 : 2 + 2 * idx + 1 ≠ 1 := (by omega)
      simp only [hne0, hne1, ↓reduceIte, show 2 + 2 * idx + 1 - 2 = 2 * idx + 1 by omega,
        show (2 * idx + 1) / 2 = idx by omega, show (2 * idx + 1) % 2 = 1 by omega,
        Bool.xor_true]

/-- Encode a single `B2Gate` relative to wire-count bound `W`. -/
def encodeB2Gate (W : Nat) (g : NearMaxCircuitAndLinearBounds.B2Gate) : Nat :=
  g.lhs + W * (g.rhs + W * encodeB2Op g.op)

/-- Encode a list of `B2Gate`s in execution order using radix `16 * W * W`. -/
def encodeB2Gates (W : Nat) : List NearMaxCircuitAndLinearBounds.B2Gate → Nat
  | [] => 0
  | g :: gs => encodeB2Gate W g + (16 * W * W) * encodeB2Gates W gs

/-- Single-gate decoding step used by both the mathematical evaluator `evalB2Code` and `ResExpr`. -/
def evalB2GateStep (W : Nat) (state : Nat × Prefix) : Nat × Prefix :=
  let rem := state.1; let wires := state.2; let lhs := rem % W; let rem1 := rem / W
  let rhs := rem1 % W; let rem2 := rem1 / W; let op := rem2 % 16; let rem3 := rem2 / 16
  let bit := evalB2OpCode op (wires.getD lhs false) (wires.getD rhs false)
  (rem3, wires ++ [bit])

/-- Evaluate mixed-radix `B_2` circuit code `idx` (`n` inputs, `G` gates) on word `x`. -/
def evalB2Code (n G idx : Nat) (x : Prefix) : Bool :=
  let W := n + G; let oCode := idx % (2 * W + 2); let rem0 := idx / (2 * W + 2)
  let finalState := (List.range G).foldl (fun st _ => evalB2GateStep W st) (rem0, x)
  evalB2OutCode oCode finalState.2

/-- Single-gate mixed-radix bound: `encodeB2Gate W g < 16 * W * W` when `g.lhs, g.rhs < W`. -/
private theorem encodeB2Gate_lt {W : Nat} {g : NearMaxCircuitAndLinearBounds.B2Gate}
    (hl : g.lhs < W) (hr : g.rhs < W) : encodeB2Gate W g < 16 * W * W := by
  have hop := encodeB2Op_lt g.op; dsimp only [encodeB2Gate]
  have h1 : g.rhs + W * encodeB2Op g.op < 16 * W := by
    have : W * encodeB2Op g.op ≤ W * 15 := Nat.mul_le_mul_left W (by omega); omega
  have h2 : W * (g.rhs + W * encodeB2Op g.op) ≤ W * (16 * W - 1) := Nat.mul_le_mul_left W (by omega)
  have hWpos : 1 ≤ W := (by omega)
  have hmul : W * (16 * W - 1) + W = 16 * W * W := by
    have : 1 ≤ 16 * W := (by omega); rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have : W ≤ W * (16 * W) := Nat.le_mul_of_pos_right W (by omega)
    have hcomm : W * (16 * W) = 16 * W * W := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    omega
  omega

/-- Gate-list mixed-radix bound: `encodeB2Gates W gs < (16 * W * W) ^ gs.length`. -/
private theorem encodeB2Gates_lt {W : Nat} (hW : 1 ≤ W) :
    ∀ (gs : List NearMaxCircuitAndLinearBounds.B2Gate),
      (∀ g ∈ gs, g.lhs < W ∧ g.rhs < W) →
      encodeB2Gates W gs < (16 * W * W) ^ gs.length := by
  intro gs
  induction gs with
  | nil => intro _; simp [encodeB2Gates]
  | cons g gs ih =>
      intro hbd; have hg := hbd g (List.mem_cons_self ..); have hglt := encodeB2Gate_lt hg.1 hg.2
      have hrest := ih (fun g' hg' => hbd g' (List.mem_cons_of_mem g hg'))
      dsimp only [encodeB2Gates]; rw [List.length_cons, Nat.pow_succ']; set B := 16 * W * W
      have hBpos : 1 ≤ B := by dsimp only [B]; exact Nat.mul_pos (Nat.mul_pos (by decide) hW) hW
      have hpow_pos : 1 ≤ B ^ gs.length := Nat.one_le_pow _ _ hBpos
      have h1 : B * encodeB2Gates W gs ≤ B * (B ^ gs.length - 1) := Nat.mul_le_mul_left B (by omega)
      calc encodeB2Gate W g + B * encodeB2Gates W gs
          < B + B * (B ^ gs.length - 1) := Nat.add_lt_add_of_lt_of_le hglt h1
        _ = B * B ^ gs.length := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : B ≤ B * B ^ gs.length := Nat.le_mul_of_pos_right B hpow_pos; omega

/-- Exact decoding of one `encodeB2Gates W (g :: gs)` step under `evalB2GateStep W`. -/
private theorem evalB2GateStep_cons {W : Nat} (g : NearMaxCircuitAndLinearBounds.B2Gate)
    (gs : List NearMaxCircuitAndLinearBounds.B2Gate) (wires : Prefix)
    (hl : g.lhs < W) (hr : g.rhs < W) :
    evalB2GateStep W (encodeB2Gates W (g :: gs), wires) =
      (encodeB2Gates W gs,
        wires ++ [g.op.eval (OracleCircuit.lookup wires g.lhs) (OracleCircuit.lookup wires g.rhs)]) := by
  have hW : 0 < W := (by omega); have hop := encodeB2Op_lt g.op; set R := encodeB2Gates W gs
  have hEq : encodeB2Gates W (g :: gs) =
      g.lhs + W * (g.rhs + W * (encodeB2Op g.op + 16 * R)) := by
    dsimp only [encodeB2Gates, encodeB2Gate, R]; simp only [Nat.mul_add]; ac_rfl
  dsimp only [evalB2GateStep]; rw [hEq]
  have hm1 : (g.lhs + W * (g.rhs + W * (encodeB2Op g.op + 16 * R))) % W = g.lhs := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
  have hd1 : (g.lhs + W * (g.rhs + W * (encodeB2Op g.op + 16 * R))) / W =
      g.rhs + W * (encodeB2Op g.op + 16 * R) := by rw [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hl, Nat.zero_add]
  rw [hm1, hd1]
  have hm2 : (g.rhs + W * (encodeB2Op g.op + 16 * R)) % W = g.rhs := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hd2 : (g.rhs + W * (encodeB2Op g.op + 16 * R)) / W = encodeB2Op g.op + 16 * R := by
    rw [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hr, Nat.zero_add]
  rw [hm2, hd2]
  have hm3 : (encodeB2Op g.op + 16 * R) % 16 = encodeB2Op g.op := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hop]
  have hd3 : (encodeB2Op g.op + 16 * R) / 16 = R := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hop, Nat.zero_add]
  rw [hm3, hd3, evalB2OpCode_encode, lookup_eq_getD, lookup_eq_getD]

/-- Iterating `evalB2GateStep W` across `gs.length` steps reproduces `evalB2Gates gs wires`. -/
private theorem foldl_evalB2GateStep_eq {W : Nat} :
    ∀ (gs : List NearMaxCircuitAndLinearBounds.B2Gate) (wires : Prefix),
      (∀ g ∈ gs, g.lhs < W ∧ g.rhs < W) →
      ((List.range gs.length).foldl (fun st _ => evalB2GateStep W st) (encodeB2Gates W gs, wires)).2 =
        NearMaxCircuitAndLinearBounds.evalB2Gates gs wires := by
  intro gs
  induction gs with
  | nil => intro _ _; rfl
  | cons g gs ih =>
      intro wires hbd; have hg := hbd g (List.mem_cons_self ..)
      rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      rw [evalB2GateStep_cons g gs wires hg.1 hg.2]
      simpa [NearMaxCircuitAndLinearBounds.evalB2Gates] using
        ih _ (fun g' hg' => hbd g' (List.mem_cons_of_mem g hg'))

/-- Completeness of mixed-radix `B_2` circuit enumeration: every language slice admitting a
`B_2` circuit of size `≤ G` (with `n ≥ 1`) is realized by some code `idx < circuitCount n G`. -/
theorem exists_idx_of_hasB2Size {L : Word → Bool} {n G : Nat} (hn : 1 ≤ n)
    (hsz : NearMaxCircuitAndLinearBounds.HasB2Size L n G) :
    ∃ idx < circuitCount n G, ∀ x : Prefix, x.length = n → evalB2Code n G idx x = L x := by
  rcases hsz with ⟨C, hCle, hwf, hvc, heval⟩; set P := C.padGates G; set W := n + G; have hW : 1 ≤ W := (by omega)
  have hPlen : P.gates.length = G := by
    dsimp only [P, NearMaxCircuitAndLinearBounds.B2Circuit.padGates]; rw [List.length_append, List.length_replicate]
    have : C.gates.length ≤ G := hCle; omega
  have hPout : P.out.valid W = true := by
    have hco := hwf.1; dsimp only [P, NearMaxCircuitAndLinearBounds.B2Circuit.padGates]
    cases ho : C.out with
    | const _ => rfl
    | wire idx neg =>
      rw [ho] at hco; simp only [NearMaxCircuitAndLinearBounds.B2Out.valid, decide_eq_true_eq] at hco ⊢
      have : C.gates.length ≤ G := hCle; omega
  have hPgates : ∀ g ∈ P.gates, g.lhs < W ∧ g.rhs < W := by
    intro g hg; dsimp only [P, NearMaxCircuitAndLinearBounds.B2Circuit.padGates] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
      have hw := hwf.2 ⟨i, hi⟩; dsimp only at hw; rw [hvc] at hw; have : C.gates.length ≤ G := hCle
      exact ⟨by omega, by omega⟩
    · rcases List.mem_replicate.mp h2 with ⟨_, rfl⟩
      dsimp only; exact ⟨by omega, by omega⟩
  set idx := encodeB2Out P.out + (2 * W + 2) * encodeB2Gates W P.gates
  have hout_lt : encodeB2Out P.out < 2 * W + 2 := encodeB2Out_lt hPout
  have hgates_lt : encodeB2Gates W P.gates < (16 * W * W) ^ G := by
    rw [← hPlen]; exact encodeB2Gates_lt hW P.gates hPgates
  have hidx_lt : idx < circuitCount n G := by
    dsimp only [circuitCount, idx]; set A := 2 * W + 2; set B := (16 * W * W) ^ G
    have hBpos : 1 ≤ B := Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (by decide) hW) hW)
    have h1 : A * encodeB2Gates W P.gates ≤ A * (B - 1) := Nat.mul_le_mul_left A (by omega)
    have h2 : A * (B - 1) + A = A * B := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]; have : A ≤ A * B := Nat.le_mul_of_pos_right A hBpos; omega
    omega
  refine ⟨idx, hidx_lt, fun x hx => ?_⟩
  dsimp only [evalB2Code]
  have hmod : idx % (2 * W + 2) = encodeB2Out P.out := by
    dsimp only [idx]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hout_lt]
  have hdiv : idx / (2 * W + 2) = encodeB2Gates W P.gates := by
    dsimp only [idx]; rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hout_lt, Nat.zero_add]
  change evalB2OutCode (idx % (2 * W + 2))
    (((List.range G).foldl (fun st _ => evalB2GateStep W st) (idx / (2 * W + 2), x)).2) = L x
  rw [hmod, hdiv, ← hPlen, foldl_evalB2GateStep_eq P.gates x hPgates, evalB2OutCode_encode]
  have hpad_x : NearMaxCircuitAndLinearBounds.padInput P.varCount x = x := by
    apply NearMaxCircuitAndLinearBounds.padInput_eq_self
    dsimp only [P, NearMaxCircuitAndLinearBounds.B2Circuit.padGates]; omega
  have hPeval : P.eval x = L x := by rw [NearMaxCircuitAndLinearBounds.B2Circuit.padGates_eval hwf G x, heval x hx]
  simpa [NearMaxCircuitAndLinearBounds.B2Circuit.eval, hpad_x] using hPeval

/-! ### Pure-`Nat` Circuit Counting Bounds -/

/-- For `n ≥ 6`, `n + 2 ≤ 2 ^ (n - 2)`. -/
private theorem add_two_le_two_pow_sub_two {n : Nat} (hn : 6 ≤ n) : n + 2 ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsub : k + 1 - 2 = (k - 2) + 1 := (by omega); rw [hsub, Nat.pow_succ]; omega

/-- Sharp counting bound (Lutz 1990 Theorem 5.4): whenever `n ≥ 6` and `G ≤ 2 ^ n / (8 * n)`,
`circuitCount n G ≤ 2 ^ (2 ^ n - 2 ^ (n - 2))`. -/
theorem circuitCount_le_two_pow_sub_quarter {n G : Nat} (hn : 6 ≤ n)
    (hG : G ≤ 2 ^ n / (8 * n)) :
    circuitCount n G ≤ 2 ^ (2 ^ n - 2 ^ (n - 2)) := by
  have h8nG : 8 * n * G ≤ 2 ^ n := Nat.le_trans (Nat.mul_le_mul_left (8 * n) hG) (Nat.mul_div_le (2 ^ n) (8 * n))
  have hG_le : G ≤ 2 ^ (n - 3) := by
    have h23 : 2 ^ n = 8 * 2 ^ (n - 3) := by
      conv_lhs => rw [show n = (n - 3) + 3 by omega]
      rw [Nat.pow_add, show (2 : Nat) ^ 3 = 8 by decide, Nat.mul_comm]
    have : 8 * G ≤ 8 * n * G := by
      have : 8 ≤ 8 * n := (by omega)
      calc 8 * G ≤ (8 * n) * G := Nat.mul_le_mul_right G this
        _ = 8 * n * G := rfl
    omega
  have hn_le : n + 2 ≤ 2 ^ (n - 2) := add_two_le_two_pow_sub_two hn
  have hW_le : n + G ≤ 2 ^ n := by
    have h2 : 2 ^ (n - 2) + 2 ^ (n - 3) ≤ 2 ^ n := by
      have h22 : 2 ^ n = 4 * 2 ^ (n - 2) := by
        conv_lhs => rw [show n = (n - 2) + 2 by omega]
        rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_comm]
      have h23 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
        conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega]
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    omega
  have hout : 2 * (n + G) + 2 ≤ 2 ^ (n + 2) := by
    have h1 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_comm]
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
  have hgate : 16 * (n + G) * (n + G) ≤ 2 ^ (2 * n + 4) := by
    have h1 : 16 * (n + G) * (n + G) ≤ 16 * 2 ^ n * 2 ^ n := by
      calc 16 * (n + G) * (n + G) ≤ 16 * 2 ^ n * (n + G) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hW_le)
        _ ≤ 16 * 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ hW_le
    have h2 : 16 * 2 ^ n * 2 ^ n = 2 ^ (2 * n + 4) := by
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    omega
  have hexp : n + 2 + (2 * n + 4) * G ≤ 2 ^ n - 2 ^ (n - 2) := by
    have h23 : 2 ^ n = 8 * 2 ^ (n - 3) := by
      conv_lhs => rw [show n = (n - 3) + 3 by omega]
      rw [Nat.pow_add, show (2 : Nat) ^ 3 = 8 by decide, Nat.mul_comm]
    have h22 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
      conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : 8 * ((2 * n + 4) * G) ≤ 3 * (8 * n * G) := by
      have : 8 * (2 * n + 4) ≤ 24 * n := (by omega)
      calc 8 * ((2 * n + 4) * G) = (8 * (2 * n + 4)) * G := (Nat.mul_assoc _ _ _).symm
        _ ≤ (24 * n) * G := Nat.mul_le_mul_right G this
        _ = 3 * (8 * n * G) := by rw [show 24 = 3 * 8 by decide, Nat.mul_assoc 3 8 n, Nat.mul_assoc 3 (8 * n) G]
    have hmul : (2 * n + 4) * G ≤ 3 * 2 ^ (n - 3) := (by omega); omega
  dsimp only [circuitCount]
  calc (2 * (n + G) + 2) * (16 * (n + G) * (n + G)) ^ G
      ≤ 2 ^ (n + 2) * (2 ^ (2 * n + 4)) ^ G :=
        Nat.mul_le_mul hout (Nat.pow_le_pow_left hgate G)
    _ = 2 ^ (n + 2 + (2 * n + 4) * G) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2 ^ (2 ^ n - 2 ^ (n - 2)) := Nat.pow_le_pow_right (by decide) hexp

/-- Unconditional coarse upper bound on `circuitCount n G` (used for `p_2` quasipolynomial time
bounds when `G = n ^ k`). -/
theorem circuitCount_le_two_pow_coarse (n G : Nat) :
    circuitCount n G ≤ 2 ^ (2 * (n + G) + 2 + G * (4 + 2 * (n + G))) := by
  set W := n + G; have hW : W < 2 ^ W := Nat.lt_two_pow_self
  have hout : 2 * W + 2 ≤ 2 ^ (2 * W + 2) := Nat.le_of_lt Nat.lt_two_pow_self
  have hgate : 16 * W * W ≤ 2 ^ (4 + 2 * W) := by
    have h1 : W * W ≤ 2 ^ W * 2 ^ W := Nat.mul_le_mul (Nat.le_of_lt hW) (Nat.le_of_lt hW)
    have h2 : 16 * (W * W) ≤ 16 * (2 ^ W * 2 ^ W) := Nat.mul_le_mul_left 16 h1
    have h3 : 16 * (2 ^ W * 2 ^ W) = 2 ^ (4 + 2 * W) := by
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    calc 16 * W * W = 16 * (W * W) := Nat.mul_assoc 16 W W
      _ ≤ 2 ^ (4 + 2 * W) := h3 ▸ h2
  dsimp only [circuitCount]
  calc (2 * W + 2) * (16 * W * W) ^ G
      ≤ 2 ^ (2 * W + 2) * (2 ^ (4 + 2 * W)) ^ G :=
        Nat.mul_le_mul hout (Nat.pow_le_pow_left hgate G)
    _ = 2 ^ (2 * W + 2 + G * (4 + 2 * W)) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm G]

/-! ### Alive-Circuit Counter and Majority-Vote / Martingale Specifications -/

/-- Whether circuit code `idx` (`n` inputs, `G` gates) agrees with prefix `w` on the first `r`
strings of slice `n`. -/
def circuitAgreesSlice (n G idx r : Nat) (w : Prefix) : Bool :=
  (List.range r).foldl (fun ok j =>
    if ok then evalB2Code n G idx (natToWord (sliceStart n + j)) == w.getD (sliceStart n + j) false
    else false) true

/-- Number of circuit codes `idx < circuitCount n G` agreeing with prefix `w` on the first `r`
strings of slice `n`. -/
def aliveB2 (n G r : Nat) (w : Prefix) : Nat :=
  (List.range (circuitCount n G)).foldl
    (fun acc idx => if circuitAgreesSlice n G idx r w then acc + 1 else acc) 0

/-- Helper: `circuitAgreesSlice` on `r = 0` is always `true`. -/
private theorem circuitAgreesSlice_zero (n G idx : Nat) (w : Prefix) :
    circuitAgreesSlice n G idx 0 w = true := rfl

/-- Helper: `aliveB2 n G 0 w = circuitCount n G`. -/
private theorem aliveB2_zero (n G : Nat) (w : Prefix) :
    aliveB2 n G 0 w = circuitCount n G := by
  dsimp only [aliveB2]; have hfold : ∀ k a, (List.range k).foldl
      (fun acc idx => if circuitAgreesSlice n G idx 0 w then acc + 1 else acc) a = a + k := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih a]
      simp [circuitAgreesSlice_zero]; omega
  simpa using hfold (circuitCount n G) 0

/-- Helper: `aliveB2 n G r w ≤ circuitCount n G`. -/
private theorem aliveB2_le_count (n G r : Nat) (w : Prefix) :
    aliveB2 n G r w ≤ circuitCount n G := by
  dsimp only [aliveB2]; have hfold : ∀ k a, (List.range k).foldl
      (fun acc idx => if circuitAgreesSlice n G idx r w then acc + 1 else acc) a ≤ a + k := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; have h1 := ih a
      split_ifs <;> omega
  simpa using hfold (circuitCount n G) 0

/-- Helper: `circuitAgreesSlice` is invariant under extending `w` past `sliceStart n + r`. -/
private theorem circuitAgreesSlice_snoc_ge (n G idx r : Nat) (w : Prefix) (b : Bool)
    (hge : sliceStart n + r ≤ w.length) :
    circuitAgreesSlice n G idx r (w ++ [b]) = circuitAgreesSlice n G idx r w := by
  dsimp only [circuitAgreesSlice]
  have hfold : ∀ (l : List Nat) (init : Bool), (∀ j ∈ l, sliceStart n + j < w.length) →
      l.foldl (fun ok j =>
        if ok then evalB2Code n G idx (natToWord (sliceStart n + j)) ==
          (w ++ [b]).getD (sliceStart n + j) false else false) init =
      l.foldl (fun ok j =>
        if ok then evalB2Code n G idx (natToWord (sliceStart n + j)) ==
          w.getD (sliceStart n + j) false else false) init := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a as ih =>
      intro init hall; simp only [List.foldl_cons]
      have ha : sliceStart n + a < w.length := hall a (List.mem_cons_self ..)
      have hget : (w ++ [b]).getD (sliceStart n + a) false = w.getD (sliceStart n + a) false := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ ha,
          List.getElem_append_left ha]
      rw [hget]; exact ih _ (fun j hj => hall j (List.mem_cons_of_mem a hj))
  exact hfold (List.range r) true (fun j hj => by have := List.mem_range.mp hj; omega)

/-- Exact step equation for `circuitAgreesSlice` when `w.length = sliceStart n + r`. -/
private theorem circuitAgreesSlice_snoc_eq (n G idx r : Nat) (w : Prefix) (b : Bool)
    (heq : w.length = sliceStart n + r) :
    circuitAgreesSlice n G idx (r + 1) (w ++ [b]) =
      (circuitAgreesSlice n G idx r w &&
        (evalB2Code n G idx (natToWord (sliceStart n + r)) == b)) := by
  conv_lhs => dsimp only [circuitAgreesSlice]
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hprev : (List.range r).foldl (fun ok j =>
      if ok then evalB2Code n G idx (natToWord (sliceStart n + j)) ==
        (w ++ [b]).getD (sliceStart n + j) false else false) true =
      circuitAgreesSlice n G idx r w :=
    circuitAgreesSlice_snoc_ge n G idx r w b (by omega)
  rw [hprev]
  have hlast : (w ++ [b]).getD (sliceStart n + r) false = b := by
    rw [← heq, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]; simp
  rw [hlast]
  cases circuitAgreesSlice n G idx r w <;> simp

/-- Exact conservation of `aliveB2`: splitting on the next bit `false` vs `true` partitions
every alive circuit into exactly one of the two children. -/
theorem aliveB2_add_children (n G r : Nat) (w : Prefix) (heq : w.length = sliceStart n + r) :
    aliveB2 n G (r + 1) (w ++ [false]) + aliveB2 n G (r + 1) (w ++ [true]) = aliveB2 n G r w := by
  dsimp only [aliveB2]; have hfold : ∀ k a0 a1 a, a0 + a1 = a →
      (List.range k).foldl
        (fun acc idx => if circuitAgreesSlice n G idx (r + 1) (w ++ [false]) then acc + 1 else acc) a0 +
      (List.range k).foldl
        (fun acc idx => if circuitAgreesSlice n G idx (r + 1) (w ++ [true]) then acc + 1 else acc) a1 =
      (List.range k).foldl
        (fun acc idx => if circuitAgreesSlice n G idx r w then acc + 1 else acc) a := by
    intro k
    induction k with
    | zero => intro a0 a1 a h; simpa using h
    | succ k ih =>
      intro a0 a1 a h; simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih a0 a1 a h
      rw [circuitAgreesSlice_snoc_eq n G k r w false heq,
        circuitAgreesSlice_snoc_eq n G k r w true heq]
      cases circuitAgreesSlice n G k r w <;> cases evalB2Code n G k (natToWord (sliceStart n + r)) <;>
        simp <;> omega
  exact hfold (circuitCount n G) 0 0 0 rfl

/-- If `idx < circuitCount n G` agrees with `w` on the first `r` strings of slice `n`, then
`1 ≤ aliveB2 n G r w`. -/
private theorem aliveB2_pos_of_agrees {n G idx r : Nat} {w : Prefix}
    (hidx : idx < circuitCount n G) (hag : circuitAgreesSlice n G idx r w = true) :
    1 ≤ aliveB2 n G r w := by
  dsimp only [aliveB2]; have hmono : ∀ (l : List Nat) (a b : Nat), a ≤ b →
      l.foldl (fun acc j => if circuitAgreesSlice n G j r w then acc + 1 else acc) a ≤
      l.foldl (fun acc j => if circuitAgreesSlice n G j r w then acc + 1 else acc) b := by
    intro l
    induction l with
    | nil => intro _ _ h; exact h
    | cons x xs ih =>
      intro a b h; simp only [List.foldl_cons]
      apply ih; split_ifs <;> omega
  have hstep : ∀ k a, idx < k →
      a + 1 ≤ (List.range k).foldl
        (fun acc j => if circuitAgreesSlice n G j r w then acc + 1 else acc) a := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro a hlt; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hk : idx = k
      · subst hk; rw [hag]; simp only [↓reduceIte]
        have hge : ∀ m b, b ≤ (List.range m).foldl
            (fun acc j => if circuitAgreesSlice n G j r w then acc + 1 else acc) b := by
          intro m
          induction m with
          | zero => intro b; simp
          | succ m ihm =>
            intro b; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have := ihm b; split_ifs <;> omega
        have := hge idx a; omega
      · have h1 := ih a (by omega)
        split_ifs <;> omega
  exact hstep (circuitCount n G) 0 hidx

/-- If `A` has a `B_2` circuit of size `≤ G` at slice `n ≥ 1`, then on any prefix `w` extending
`charPrefix A (sliceStart (n + 1))`, `1 ≤ aliveB2 n G (2 ^ n) w`. -/
theorem aliveB2_pos_of_hasB2Size {A : CantorSeq} {n G : Nat} {w : Prefix} (hn : 1 ≤ n)
    (hsz : NearMaxCircuitAndLinearBounds.HasB2Size (langOfSeq A) n G)
    (hExt : Extends w A) (hlen : sliceStart (n + 1) ≤ w.length) :
    1 ≤ aliveB2 n G (2 ^ n) w := by
  obtain ⟨idx, hidx, heval⟩ := exists_idx_of_hasB2Size hn hsz
  apply aliveB2_pos_of_agrees hidx
  dsimp only [circuitAgreesSlice]; have hfold : ∀ k, k ≤ 2 ^ n →
      (List.range k).foldl (fun ok j =>
        if ok then evalB2Code n G idx (natToWord (sliceStart n + j)) ==
          w.getD (sliceStart n + j) false else false) true = true := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      simp only [↓reduceIte]
      have hlt_sl : sliceStart n + k < sliceStart (n + 1) := by
        dsimp only [sliceStart]; rw [Nat.pow_succ]; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
      have hlen_x : (natToWord (sliceStart n + k)).length = n := natToWord_length_of_slice (by omega) hlt_sl
      have h1 : evalB2Code n G idx (natToWord (sliceStart n + k)) = A (sliceStart n + k) := by
        rw [heval _ hlen_x]; dsimp only [langOfSeq]; rw [wordToNat_natToWord]
      have h2 : w.getD (sliceStart n + k) false = A (sliceStart n + k) := by
        have hlt_w : sliceStart n + k < w.length := (by omega)
        rw [List.getD_eq_getElem _ _ hlt_w, hExt (sliceStart n + k) hlt_w]
      rw [h1, h2, beq_self_eq_true]
  exact hfold (2 ^ n) (le_refl _)

/-! ### Mathematical Majority-Vote Constructor and Martingale Component for `SIZE_B2` -/

/-- Exact majority-vote avoidance constructor for `SIZE_B2 gfn`: pads `w` to slice
`n = (natToWord (i + |w| + 1)).length + 6`, and if `gfn n ≤ 2 ^ n / (8 * n)`, iteratively appends
the minority bit `c1 ≤ c0` across all `2 ^ n` strings of slice `n`, driving `aliveB2` to `0`. -/
def sizeB2Avoid (gfn : Nat → Nat) (i : Nat) (w : Prefix) : Prefix :=
  let n := (natToWord (i + w.length + 1)).length + 6; let u := w ++ List.replicate (sliceStart n - w.length) false
  let G := gfn n
  if G ≤ 2 ^ n / (8 * n) then
    (List.range (2 ^ n)).foldl (fun acc j =>
      let c0 := aliveB2 n G (j + 1) (acc ++ [false]); let c1 := aliveB2 n G (j + 1) (acc ++ [true])
      acc ++ [decide (c1 ≤ c0)]) u
  else
    u ++ [false]

/-- `sizeB2Avoid gfn i w` strictly extends `w`, and whenever `gfn n ≤ 2 ^ n / (8 * n)`, leaves
zero alive circuits of size `≤ gfn n` on slice `n = (natToWord (i + |w| + 1)).length + 6`. -/
theorem sizeB2Avoid_spec (gfn : Nat → Nat) (i : Nat) (w : Prefix) :
    let n := (natToWord (i + w.length + 1)).length + 6
    StrictPrefixExtends w (sizeB2Avoid gfn i w) ∧
    (gfn n ≤ 2 ^ n / (8 * n) →
      (sizeB2Avoid gfn i w).length = sliceStart (n + 1) ∧
      aliveB2 n (gfn n) (2 ^ n) (sizeB2Avoid gfn i w) = 0) := by
  intro n; have hls := linearSliceIndex_spec i w.length; have hws := hls.1
  have hws_n : w.length < sliceStart n := by
    have : sliceStart ((natToWord (i + w.length + 1)).length + 1) ≤ sliceStart n := by
      dsimp only [sliceStart, n]; exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
    omega
  set u := w ++ List.replicate (sliceStart n - w.length) false
  have hu_len : u.length = sliceStart n := by simp [u]; omega
  have hu_ext : PrefixExtends w u := ⟨List.replicate (sliceStart n - w.length) false, rfl⟩; dsimp only [sizeB2Avoid]
  change StrictPrefixExtends w (if gfn n ≤ 2 ^ n / (8 * n) then _ else u ++ [false]) ∧ _
  split_ifs with hG
  · have hfold : ∀ k,
        let acc := (List.range k).foldl (fun acc j =>
          let c0 := aliveB2 n (gfn n) (j + 1) (acc ++ [false]); let c1 := aliveB2 n (gfn n) (j + 1) (acc ++ [true])
          acc ++ [decide (c1 ≤ c0)]) u
        PrefixExtends u acc ∧ acc.length = sliceStart n + k ∧
        aliveB2 n (gfn n) k acc * 2 ^ k ≤ circuitCount n (gfn n) := by
      intro k
      induction k with
      | zero =>
        simp only [List.range_zero, List.foldl_nil, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
        exact ⟨⟨[], by simp⟩, hu_len, by rw [aliveB2_zero]⟩
      | succ k ih =>
        rcases ih with ⟨hext, hlen, hcnt⟩
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set acc := (List.range k).foldl (fun acc j =>
          let c0 := aliveB2 n (gfn n) (j + 1) (acc ++ [false]); let c1 := aliveB2 n (gfn n) (j + 1) (acc ++ [true])
          acc ++ [decide (c1 ≤ c0)]) u
        set c0 := aliveB2 n (gfn n) (k + 1) (acc ++ [false]); set c1 := aliveB2 n (gfn n) (k + 1) (acc ++ [true])
        have hsum : c0 + c1 = aliveB2 n (gfn n) k acc := aliveB2_add_children n (gfn n) k acc hlen
        have hhalf : 2 * aliveB2 n (gfn n) (k + 1) (acc ++ [decide (c1 ≤ c0)]) ≤ aliveB2 n (gfn n) k acc := by
          by_cases hle : c1 ≤ c0
          · simp only [hle, decide_true]; change 2 * c1 ≤ _; omega
          · simp only [hle, decide_false]; change 2 * c0 ≤ _; omega
        refine ⟨?_, by simp [hlen]; omega, ?_⟩
        · rcases hext with ⟨sfx, hsfx⟩
          exact ⟨sfx ++ [decide (c1 ≤ c0)], by rw [← List.append_assoc, hsfx]⟩
        · calc aliveB2 n (gfn n) (k + 1) (acc ++ [decide (c1 ≤ c0)]) * 2 ^ (k + 1)
              = (2 * aliveB2 n (gfn n) (k + 1) (acc ++ [decide (c1 ≤ c0)])) * 2 ^ k := by
                rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2]
            _ ≤ aliveB2 n (gfn n) k acc * 2 ^ k := Nat.mul_le_mul_right _ hhalf
            _ ≤ circuitCount n (gfn n) := hcnt
    obtain ⟨hext, hlen, hcnt⟩ := hfold (2 ^ n); dsimp only at hext hlen hcnt
    set finW := (List.range (2 ^ n)).foldl (fun acc j =>
      let c0 := aliveB2 n (gfn n) (j + 1) (acc ++ [false]); let c1 := aliveB2 n (gfn n) (j + 1) (acc ++ [true])
      acc ++ [decide (c1 ≤ c0)]) u
    have hsn1 : sliceStart n + 2 ^ n = sliceStart (n + 1) := by
      dsimp only [sliceStart]; have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
    have hC_lt : circuitCount n (gfn n) < 2 ^ (2 ^ n) := by
      have h1 := circuitCount_le_two_pow_sub_quarter (by omega : 6 ≤ n) hG
      have h2 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
      have h3 : 2 ^ (n - 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by decide) (by omega))
    have halive0 : aliveB2 n (gfn n) (2 ^ n) finW = 0 := by
      by_contra hne
      have hge1 : 1 ≤ aliveB2 n (gfn n) (2 ^ n) finW := Nat.pos_of_ne_zero hne
      have : 2 ^ (2 ^ n) ≤ aliveB2 n (gfn n) (2 ^ n) finW * 2 ^ (2 ^ n) := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ (2 ^ n)) hge1
      omega
    have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    change StrictPrefixExtends w finW ∧
      (gfn n ≤ 2 ^ n / (8 * n) → finW.length = sliceStart (n + 1) ∧ aliveB2 n (gfn n) (2 ^ n) finW = 0)
    refine ⟨⟨?_, by omega⟩, fun _ => ⟨by omega, halive0⟩⟩
    rcases hu_ext with ⟨s1, hs1⟩; rcases hext with ⟨s2, hs2⟩; exact ⟨s1 ++ s2, by rw [← hs2, ← hs1, List.append_assoc]⟩
  · refine ⟨⟨?_, by simp [hu_len]; omega⟩, fun h => (hG h).elim⟩
    rcases hu_ext with ⟨s1, hs1⟩; exact ⟨s1 ++ [false], by rw [← hs1, List.append_assoc]⟩

/-- Scaling exponent for `sizeB2Comp`: `0` on `n < 6`, and `2 ^ n - 2 ^ (n - 2)` on `n ≥ 6`. -/
def sizeB2Exp (n : Nat) : Nat :=
  if n < 6 then 0 else 2 ^ n - 2 ^ (n - 2)

/-- Martingale slice component for `SIZE_B2 gfn` using scaling `sizeB2Exp`. -/
def sizeB2Comp (gfn : Nat → Nat) (n : Nat) (w : Prefix) : Nat :=
  if n < 6 then 1
  else if gfn n ≤ 2 ^ n / (8 * n) then
    let r := min (w.length - sliceStart n) (2 ^ n)
    (2 ^ sizeB2Exp n - circuitCount n (gfn n)) + aliveB2 n (gfn n) r w * 2 ^ r
  else 2 ^ sizeB2Exp n

/-- Inactivity of `sizeB2Comp`: for `w.length ≤ sliceStart n`, `sizeB2Comp gfn n w = 2 ^ sizeB2Exp n`. -/
private theorem sizeB2Comp_inact (gfn : Nat → Nat) (n : Nat) (w : Prefix)
    (hw : w.length ≤ sliceStart n) :
    sizeB2Comp gfn n w = 2 ^ sizeB2Exp n := by
  dsimp only [sizeB2Comp]
  split_ifs with hlt hG
  · simp [sizeB2Exp, hlt]
  · have hsub0 : w.length - sliceStart n = 0 := by omega
    have hmin : min (w.length - sliceStart n) (2 ^ n) = 0 := by rw [hsub0]; exact Nat.zero_min _
    rw [hmin, aliveB2_zero, Nat.pow_zero, Nat.mul_one]
    have hcle : circuitCount n (gfn n) ≤ 2 ^ sizeB2Exp n := by
      dsimp only [sizeB2Exp]; simp only [hlt, ↓reduceIte]; exact circuitCount_le_two_pow_sub_quarter (by omega) hG
    omega
  · rfl

/-- Exact conservation of `sizeB2Comp`:
`2 * sizeB2Comp gfn n w = sizeB2Comp gfn n (w ++ [false]) + sizeB2Comp gfn n (w ++ [true])`. -/
private theorem sizeB2Comp_cons (gfn : Nat → Nat) (n : Nat) (w : Prefix) :
    2 * sizeB2Comp gfn n w =
      sizeB2Comp gfn n (w ++ [false]) + sizeB2Comp gfn n (w ++ [true]) := by
  by_cases hlt : n < 6
  · simp [sizeB2Comp, hlt]
  · by_cases hG : gfn n ≤ 2 ^ n / (8 * n)
    · by_cases hpre : w.length < sliceStart n
      · have h0 := sizeB2Comp_inact gfn n w (by omega)
        have h1 := sizeB2Comp_inact gfn n (w ++ [false]) (by simp; omega)
        have h2 := sizeB2Comp_inact gfn n (w ++ [true]) (by simp; omega); omega
      · by_cases hpost : sliceStart n + 2 ^ n ≤ w.length
        · have hsame : ∀ b : Bool, sizeB2Comp gfn n (w ++ [b]) = sizeB2Comp gfn n w := by
            intro b; dsimp only [sizeB2Comp]; simp only [hlt, hG, ↓reduceIte, List.length_append, List.length_singleton]
            rw [show min (w.length + 1 - sliceStart n) (2 ^ n) = 2 ^ n by omega,
              show min (w.length - sliceStart n) (2 ^ n) = 2 ^ n by omega]
            congr 2
            dsimp only [aliveB2]; have hfold : ∀ k a, (List.range k).foldl
                (fun acc idx => if circuitAgreesSlice n (gfn n) idx (2 ^ n) (w ++ [b]) then acc + 1 else acc) a =
                (List.range k).foldl
                (fun acc idx => if circuitAgreesSlice n (gfn n) idx (2 ^ n) w then acc + 1 else acc) a := by
              intro k
              induction k with
              | zero => intro _; rfl
              | succ k ih =>
                intro a
                simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                  ih a, circuitAgreesSlice_snoc_ge n (gfn n) k (2 ^ n) w b hpost]
            exact hfold (circuitCount n (gfn n)) 0
          rw [hsame false, hsame true]; omega
        · set r := w.length - sliceStart n
          have heq : w.length = sliceStart n + r := (by omega)
          have hm0 : min (w.length - sliceStart n) (2 ^ n) = r := (by omega)
          have hm1 : min (w.length + 1 - sliceStart n) (2 ^ n) = r + 1 := (by omega)
          have hadd := aliveB2_add_children n (gfn n) r w heq; dsimp only [sizeB2Comp]
          simp only [hlt, hG, ↓reduceIte, List.length_append, List.length_singleton, hm0, hm1]; rw [Nat.pow_succ]
          set base := 2 ^ sizeB2Exp n - circuitCount n (gfn n); set a0 := aliveB2 n (gfn n) (r + 1) (w ++ [false])
          set a1 := aliveB2 n (gfn n) (r + 1) (w ++ [true]); set a := aliveB2 n (gfn n) r w
          have h1 : a0 + a1 = a := hadd
          calc 2 * (base + a * 2 ^ r)
              = 2 * base + (a0 + a1) * (2 ^ r * 2) := by
                rw [Nat.mul_add, ← h1, Nat.mul_comm 2 ((a0 + a1) * 2 ^ r), Nat.mul_assoc (a0 + a1) (2 ^ r) 2]
            _ = (base + a0 * (2 ^ r * 2)) + (base + a1 * (2 ^ r * 2)) := by rw [Nat.add_mul]; omega
    · simp [sizeB2Comp, hlt, hG]; omega

/-- Helper: `sizeB2Exp n ≤ 2 ^ n`. -/
private theorem sizeB2Exp_le (n : Nat) : sizeB2Exp n ≤ 2 ^ n := by
  dsimp only [sizeB2Exp]; split_ifs
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

/-- Upper bound: `sizeB2Comp gfn n w ≤ 2 ^ (2 * 2 ^ n + 1)`. -/
private theorem sizeB2Comp_le_pow (gfn : Nat → Nat) (n : Nat) (w : Prefix) :
    sizeB2Comp gfn n w ≤ 2 ^ (2 * 2 ^ n + 1) := by
  dsimp only [sizeB2Comp]
  split_ifs with hlt hG
  · exact Nat.one_le_two_pow
  · have hC : circuitCount n (gfn n) ≤ 2 ^ sizeB2Exp n := by
      dsimp only [sizeB2Exp]; simp only [hlt, ↓reduceIte]; exact circuitCount_le_two_pow_sub_quarter (by omega) hG
    have hE : sizeB2Exp n ≤ 2 ^ n := sizeB2Exp_le n
    have h1 : 2 ^ sizeB2Exp n - circuitCount n (gfn n) ≤ 2 ^ (2 * 2 ^ n) :=
      Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    have ha : aliveB2 n (gfn n) (min (w.length - sliceStart n) (2 ^ n)) w ≤ 2 ^ (2 ^ n) :=
      Nat.le_trans (aliveB2_le_count _ _ _ _) (Nat.le_trans hC (Nat.pow_le_pow_right (by decide) hE))
    have h2 : aliveB2 n (gfn n) (min (w.length - sliceStart n) (2 ^ n)) w *
        2 ^ (min (w.length - sliceStart n) (2 ^ n)) ≤ 2 ^ (2 * 2 ^ n) := by
      calc _ ≤ 2 ^ (2 ^ n) * 2 ^ (2 ^ n) :=
            Nat.mul_le_mul ha (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _))
        _ = 2 ^ (2 * 2 ^ n) := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.pow_succ]; omega
  · have hE : sizeB2Exp n ≤ 2 ^ n := sizeB2Exp_le n
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-! ### Unified `ResExpr` Circuit-Enumeration Engine (`evalB2Prog`, `aliveB2Prog`) -/

/-- `ResExpr` evaluating an encoded 4-bit `B_2` operation `op` (`var 2`) on `(a, b)` (`var 0, var 1`). -/
private def evalB2OpProg : ResExpr :=
  .eqNat
    (.mod (.div (.var 2)
      (.ite (.var 0) (.ite (.var 1) (.constNat 8) (.constNat 4))
        (.ite (.var 1) (.constNat 2) (.constNat 1)))) (.constNat 2))
    (.constNat 1)

/-- `ResExpr` evaluating an encoded `B2Out` (`var 0`) on `wires` (`var 1`). -/
private def evalB2OutProg : ResExpr :=
  .ite (.eqNat (.var 0) (.constNat 0)) (.constBool false)
    (.ite (.eqNat (.var 0) (.constNat 1)) (.constBool true)
      (.letIn (.bitAt (.var 1) (.div (.sub (.var 0) (.constNat 2)) (.constNat 2)))
        (.ite (.eqNat (.mod (.sub (.var 1) (.constNat 2)) (.constNat 2)) (.constNat 1))
          (.notBool (.var 0)) (.var 0))))

/-- Single-gate `ResExpr` loop body decoding one gate from `acc = (rem, wires)` (`var 1`)
with wire-count bound `W` at `var wPos`. -/
private def evalB2GateBody (wPos : Nat) : ResExpr :=
  .letIn (.fst (.var 1))
    (.letIn (.snd (.var 2))
      (.letIn (.div (.var 1) (.var (wPos + 2)))
        (.letIn (.div (.var 0) (.var (wPos + 3)))
          (.letIn (.mod (.var 0) (.constNat 16))
            (.letIn (.bitAt (.var 3) (.mod (.var 2) (.var (wPos + 5))))
              (.letIn (.bitAt (.var 4) (.mod (.var 5) (.var (wPos + 6))))
                (.mkPair (.div (.var 3) (.constNat 16))
                  (.appendBit (.var 5) evalB2OpProg))))))))

/-- `ResExpr` evaluating mixed-radix `B_2` circuit code `idx` (`var idxI`) with `G` gates
(`var gI`) and `W = n + G` (`var wI`) on word `x` (`var xI`). -/
private def evalB2Prog (xI idxI gI wI : Nat) : ResExpr :=
  .letIn (.div (.var idxI) (.add (.mul (.constNat 2) (.var wI)) (.constNat 2)))
    (.letIn (.loop (.var (gI + 1)) (.mkPair (.var 0) (.var (xI + 1))) (evalB2GateBody (wI + 3)))
      (.letIn (.snd (.var 0))
        (.letIn (.mod (.var (idxI + 3)) (.add (.mul (.constNat 2) (.var (wI + 3))) (.constNat 2)))
          evalB2OutProg)))

/-- `ResExpr` checking whether circuit code `idx` (`var idxI`) agrees with prefix `w` (`var wfI`)
on the first `r` (`var rI`) strings of slice starting at `st` (`var stI`). -/
private def circuitAgreesProg (idxI rI stI gI wI wfI : Nat) : ResExpr :=
  .loop (.var rI) (.constBool true)
    (.ite (.var 1)
      (.letIn (.natToWordE (.add (.var (stI + 2)) (.var 0)))
        (.eqBool (evalB2Prog 0 (idxI + 3) (gI + 3) (wI + 3))
          (.bitAt (.var (wfI + 3)) (.add (.var (stI + 3)) (.var 1)))))
      (.constBool false))

/-- `ResExpr` counting alive circuits in `[0, C)` (`var cI`) agreeing with `w` (`var wfI`) on the
first `r` (`var rI`) strings starting at `st` (`var stI`). -/
private def aliveB2Prog (cI rI stI gI wI wfI : Nat) : ResExpr :=
  .loop (.var cI) (.constNat 0)
    (.ite (circuitAgreesProg 0 (rI + 2) (stI + 2) (gI + 2) (wI + 2) (wfI + 2))
      (.add (.var 1) (.constNat 1)) (.var 1))

/-- `ResExpr` computing `circuitCount n G = (2 * W + 2) * (16 * W * W) ^ G` from `W` (`var wI`)
and `G` (`var gI`). -/
private def circuitCountProg (gI wI : Nat) : ResExpr :=
  .mul (.add (.mul (.constNat 2) (.var wI)) (.constNat 2))
    (.pow (.mul (.mul (.constNat 16) (.var wI)) (.var wI)) (.var gI))

/-- Helper: `Nat.size` bound for `x / d` (`(x / d).size ≤ x.size`). -/
private theorem nat_div_size_le (x d : Nat) : (x / d).size ≤ x.size :=
  Nat.size_le_size (Nat.div_le_self x d)

/-- Helper: `Nat.size` bound for `x % d` (`(x % d).size ≤ x.size`). -/
private theorem nat_mod_size_le (x d : Nat) : (x % d).size ≤ x.size :=
  Nat.size_le_size (Nat.mod_le x d)

/-- Helper: `Bounded` specification for `evalB2OpProg`. -/
private theorem evalB2OpProg_bounded (a b : Bool) (op : Nat) (rest : List Val) (M : Nat)
    (hM : 1 ≤ M) (hop : op < 16) (hrest : Val.envBitSize rest ≤ M) :
    Bounded evalB2OpProg (Val.bool a :: Val.bool b :: Val.nat op :: rest)
      (.bool (evalB2OpCode op a b)) 256 (M + 28) := by
  let env := Val.bool a :: Val.bool b :: Val.nat op :: rest; have hsz1 := nat_size_1
  have hsz2 := nat_size_2; have hsz4 := nat_size_4
  have hsz8 := nat_size_8; have hsz_op : op.size ≤ 4 := Nat.size_le.mpr (by clear * - hop; omega)
  have henv : Val.envBitSize env ≤ M + 7 := by simp only [env, Val.envBitSize, Val.bitSize]; omega
  set sh : Nat := if a then (if b then 8 else 4) else (if b then 2 else 1)
  have hsh_sz : sh.size ≤ 4 := by cases a <;> cases b <;> dsimp only [sh] <;> decide
  have hdiv_sz : (op / sh).size ≤ 4 := Nat.le_trans (nat_div_size_le op sh) hsz_op
  have hmod_sz : ((op / sh) % 2).size ≤ 4 := Nat.le_trans (nat_mod_size_le _ 2) hdiv_sz
  have hshB : Bounded (.ite (.var 0) (.ite (.var 1) (.constNat 8) (.constNat 4))
      (.ite (.var 1) (.constNat 2) (.constNat 1))) env (.nat sh) 24 (M + 16) := by
    have hva : Bounded (.var 0) env (.bool a) 2 (M + 10) :=
      (Bounded.var (env := env) (k := 0) (v := .bool a) rfl).mono (by simp [Val.bitSize]) (by simp [Val.bitSize]; omega)
    have hvb : Bounded (.var 1) env (.bool b) 2 (M + 10) :=
      (Bounded.var (env := env) (k := 1) (v := .bool b) rfl).mono (by simp [Val.bitSize]) (by simp [Val.bitSize]; omega)
    refine (Bounded.ite hva (v := .nat sh) (tt := 16) (st := M + 15) (te := 16) (se := M + 15)
      (fun ha => ?_) (fun ha => ?_)).mono (by omega) (by omega)
    · refine (Bounded.ite hvb (v := .nat sh) (tt := 8) (st := M + 14) (te := 8) (se := M + 14)
        (fun hb => ?_) (fun hb => ?_)).mono (by omega) (by omega)
      · have : sh = 8 := by simp [sh, ha, hb]
        rw [this]; exact (Bounded.constNat 8 env).mono (by simp [hsz8]) (by simp [hsz8]; omega)
      · have : sh = 4 := by simp [sh, ha, hb]
        rw [this]; exact (Bounded.constNat 4 env).mono (by simp [hsz4]) (by simp [hsz4]; omega)
    · refine (Bounded.ite hvb (v := .nat sh) (tt := 8) (st := M + 14) (te := 8) (se := M + 14)
        (fun hb => ?_) (fun hb => ?_)).mono (by omega) (by omega)
      · have : sh = 2 := by simp [sh, ha, hb]
        rw [this]; exact (Bounded.constNat 2 env).mono (by simp [hsz2]) (by simp [hsz2]; omega)
      · have : sh = 1 := by simp [sh, ha, hb]
        rw [this]; exact (Bounded.constNat 1 env).mono (by simp [hsz1]) (by simp [hsz1]; omega)
  have hdivB : Bounded (.div (.var 2) (.ite (.var 0) (.ite (.var 1) (.constNat 8) (.constNat 4))
      (.ite (.var 1) (.constNat 2) (.constNat 1)))) env (.nat (op / sh)) 140 (M + 18) :=
    (Bounded.div (Bounded.var (env := env) (k := 2) (v := .nat op) rfl) hshB).mono
      (by have : (op.size + sh.size + 2) ^ 2 ≤ 100 :=
            Nat.pow_le_pow_left (by omega : op.size + sh.size + 2 ≤ 10) 2
          simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hmodB : Bounded (.mod (.div (.var 2) (.ite (.var 0) (.ite (.var 1) (.constNat 8) (.constNat 4))
      (.ite (.var 1) (.constNat 2) (.constNat 1)))) (.constNat 2)) env (.nat ((op / sh) % 2))
      220 (M + 20) :=
    (Bounded.mod hdivB (Bounded.constNat 2 env)).mono
      (by have : ((op / sh).size + 2 + 2) ^ 2 ≤ 64 := Nat.pow_le_pow_left (by omega : (op / sh).size + 2 + 2 ≤ 8) 2
          simp only [hsz2]; omega) (by simp only [hsz2]; omega)
  exact (Bounded.eqNat hmodB (Bounded.constNat 1 env)).mono (by simp only [hsz1]; omega) (by simp only [hsz1]; omega)

/-- Helper: `Bounded` specification for `evalB2OutProg`. -/
private theorem evalB2OutProg_bounded (o : Nat) (wires : Prefix) (rest : List Val) (M : Nat)
    (hM : 1 ≤ M) (ho : o.size ≤ M) (hw : wires.length ≤ M) (hrest : Val.envBitSize rest ≤ M) :
    Bounded evalB2OutProg (Val.nat o :: Val.bits wires :: rest)
      (.bool (evalB2OutCode o wires)) (192 * (M * M)) (4 * M + 16) := by
  let env := Val.nat o :: Val.bits wires :: rest; have h1M : 1 ≤ M * M := Nat.mul_pos hM hM
  have hMM : M ≤ M * M := Nat.le_mul_of_pos_right M hM; have hsz0 := nat_size_0
  have hsz1 := nat_size_1; have hsz2 := nat_size_2
  have henv : Val.envBitSize env ≤ 3 * M + 2 := by simp only [env, Val.envBitSize, Val.bitSize]; omega
  have hsz_o2 : (o - 2).size ≤ M := Nat.le_trans (Nat.size_le_size (Nat.sub_le o 2)) ho
  have hsz_div : ((o - 2) / 2).size ≤ M := Nat.le_trans (nat_div_size_le _ 2) hsz_o2
  have hsz_mod : ((o - 2) % 2).size ≤ M := Nat.le_trans (nat_mod_size_le _ 2) hsz_o2
  have heq0 : Bounded (.eqNat (.var 0) (.constNat 0)) env (.bool (decide (o = 0))) (6 * M + 8) (3 * M + 6) :=
    (Bounded.eqNat (Bounded.var (env := env) (k := 0) (v := .nat o) rfl) (Bounded.constNat 0 env)).mono
      (by simp only [Val.bitSize, hsz0]; omega) (by simp only [Val.bitSize, hsz0]; omega)
  refine (Bounded.ite heq0 (v := .bool (evalB2OutCode o wires))
    (tt := 2) (st := 3 * M + 6) (te := 172 * (M * M)) (se := 4 * M + 14) (fun h0 => ?_) (fun h0 => ?_)).mono
    (by omega) (by omega)
  · have ho0 : o = 0 := by simpa using h0
    simp only [evalB2OutCode, ho0, ↓reduceIte]; exact (Bounded.constBool false env).mono (by omega) (by omega)
  · have hne0 : o ≠ 0 := by intro h; simp [h] at h0
    have heq1 : Bounded (.eqNat (.var 0) (.constNat 1)) env (.bool (decide (o = 1))) (6 * M + 8) (3 * M + 6) :=
      (Bounded.eqNat (Bounded.var (env := env) (k := 0) (v := .nat o) rfl) (Bounded.constNat 1 env)).mono
        (by simp only [Val.bitSize, hsz1]; omega) (by simp only [Val.bitSize, hsz1]; omega)
    refine (Bounded.ite heq1 (v := .bool (evalB2OutCode o wires))
      (tt := 2) (st := 3 * M + 6) (te := 152 * (M * M)) (se := 4 * M + 12) (fun h1 => ?_) (fun h1 => ?_)).mono
      (by omega) (by omega)
    · have ho1 : o = 1 := by simpa using h1
      simp only [evalB2OutCode, ho1, ↓reduceIte]; exact (Bounded.constBool true env).mono (by omega) (by omega)
    · have hne1 : o ≠ 1 := by intro h; simp [h] at h1
      simp only [evalB2OutCode, hne0, hne1, ↓reduceIte]
      have hsub1 : Bounded (.sub (.var 0) (.constNat 2)) env (.nat (o - 2)) (4 * M + 10) (3 * M + 7) :=
        (Bounded.sub (Bounded.var (env := env) (k := 0) (v := .nat o) rfl) (Bounded.constNat 2 env)).mono
          (by simp only [Val.bitSize, hsz2]; omega) (by simp only [Val.bitSize, hsz2]; omega)
      have hdiv1 : Bounded (.div (.sub (.var 0) (.constNat 2)) (.constNat 2)) env (.nat ((o - 2) / 2))
          (48 * (M * M)) (3 * M + 9) :=
        (Bounded.div hsub1 (Bounded.constNat 2 env)).mono
          (by have hsq : ((o - 2).size + 2 + 2) ^ 2 ≤ 25 * (M * M) := sq_coef_le 5 M (by omega : _ ≤ 5 * M)
              simp only [hsz2]; omega) (by simp only [hsz2]; omega)
      have hbit1 : Bounded (.bitAt (.var 1) (.div (.sub (.var 0) (.constNat 2)) (.constNat 2))) env
          (.bool (wires.getD ((o - 2) / 2) false)) (56 * (M * M)) (3 * M + 10) :=
        (Bounded.bitAt (Bounded.var (env := env) (k := 1) (v := .bits wires) rfl) hdiv1).mono
          (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
      refine (Bounded.letIn hbit1 (t2 := 92 * (M * M)) (s2 := 4 * M + 11) ?_).mono (by omega) (by omega)
      let b := wires.getD ((o - 2) / 2) false; let envB := Val.bool b :: env
      have henvB : Val.envBitSize envB ≤ 3 * M + 3 := by simp only [envB, Val.envBitSize, Val.bitSize]; omega
      have hsub2 : Bounded (.sub (.var 1) (.constNat 2)) envB (.nat (o - 2)) (4 * M + 10) (3 * M + 8) :=
        (Bounded.sub (Bounded.var (env := envB) (k := 1) (v := .nat o) rfl) (Bounded.constNat 2 envB)).mono
          (by simp only [Val.bitSize, hsz2]; omega) (by simp only [Val.bitSize, hsz2]; omega)
      have hmod2 : Bounded (.mod (.sub (.var 1) (.constNat 2)) (.constNat 2)) envB (.nat ((o - 2) % 2))
          (48 * (M * M)) (3 * M + 9) :=
        (Bounded.mod hsub2 (Bounded.constNat 2 envB)).mono
          (by have hsq : ((o - 2).size + 2 + 2) ^ 2 ≤ 25 * (M * M) := sq_coef_le 5 M (by omega : _ ≤ 5 * M)
              simp only [hsz2]; omega) (by simp only [hsz2]; omega)
      have heqm : Bounded (.eqNat (.mod (.sub (.var 1) (.constNat 2)) (.constNat 2)) (.constNat 1)) envB
          (.bool (decide ((o - 2) % 2 = 1))) (64 * (M * M)) (3 * M + 10) :=
        (Bounded.eqNat hmod2 (Bounded.constNat 1 envB)).mono (by simp only [hsz1]; omega) (by simp only [hsz1]; omega)
      refine (Bounded.ite heqm (v := .bool (if (o - 2) % 2 = 1 then !b else b))
        (tt := 6) (st := 3 * M + 10) (te := 4) (se := 3 * M + 10) (fun hm => ?_) (fun hm => ?_)).mono
        (by omega) (by omega)
      · have h1m : (o - 2) % 2 = 1 := by simpa using hm
        simp only [h1m, ↓reduceIte]
        exact (Bounded.notBool (Bounded.var (env := envB) (k := 0) (v := .bool b) rfl)).mono
          (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
      · have hnm : (o - 2) % 2 ≠ 1 := by intro h; simp [h] at hm
        simp only [hnm, ↓reduceIte]; exact (Bounded.var (env := envB) (k := 0) (v := .bool b) rfl).mono
          (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)

/-- Helper: `Bounded` specification for `evalB2GateBody`. -/
private theorem evalB2GateBody_bounded (wPos W : Nat) (rem : Nat) (wires : Prefix) (j : Nat)
    (env1 : List Val) (M : Nat) (hM : 2 ≤ M)
    (hwPos : (Val.nat j :: Val.pair (.nat rem) (.bits wires) :: env1).getD wPos (.nat 0) = .nat W)
    (hrem : rem.size ≤ M) (hwl : wires.length ≤ M) (hW : W.size ≤ M)
    (hj : j.size ≤ M) (henv1 : Val.envBitSize env1 ≤ 4 * M) :
    Bounded (evalB2GateBody wPos) (Val.nat j :: Val.pair (.nat rem) (.bits wires) :: env1)
      (.pair (.nat (evalB2GateStep W (rem, wires)).1) (.bits (evalB2GateStep W (rem, wires)).2))
      (256 * (M * M) + 400) (40 * M) := by
  let env0 := Val.nat j :: Val.pair (.nat rem) (.bits wires) :: env1
  have h1M : 1 ≤ M * M := Nat.mul_pos (by clear * - hM; omega) (by clear * - hM; omega)
  have hMM : M ≤ M * M := Nat.le_mul_of_pos_right M (by clear * - hM; omega)
  have h4M2 : 4 ≤ M * M := Nat.mul_le_mul hM hM
  have h2M : 2 * M ≤ M * M := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left M hM
  have hsz16 := nat_size_16; set rem1 := rem / W; set rem2 := rem1 / W; set op := rem2 % 16; set rem3 := rem2 / 16
  set b := wires.getD (rem1 % W) false; set a := wires.getD (rem % W) false
  have hsz_r1 : rem1.size ≤ M := Nat.le_trans (nat_div_size_le rem W) hrem
  have hsz_r2 : rem2.size ≤ M := Nat.le_trans (nat_div_size_le rem1 W) hsz_r1
  have hsz_r3 : rem3.size ≤ M := Nat.le_trans (nat_div_size_le rem2 16) hsz_r2
  have hop_lt : op < 16 := Nat.mod_lt rem2 (by decide); have hsz_op : op.size ≤ 4 := Nat.size_le.mpr (by omega)
  have hsz_m1 : (rem % W).size ≤ M := Nat.le_trans (nat_mod_size_le rem W) hrem
  have hsz_m2 : (rem1 % W).size ≤ M := Nat.le_trans (nat_mod_size_le rem1 W) hsz_r1; let e1 := Val.nat rem :: env0
  let e2 := Val.bits wires :: e1; let e3 := Val.nat rem1 :: e2; let e4 := Val.nat rem2 :: e3; let e5 := Val.nat op :: e4
  let e6 := Val.bool b :: e5; let e7 := Val.bool a :: e6
  have he0 : Val.envBitSize env0 ≤ 7 * M + 4 := by simp only [env0, Val.envBitSize, Val.bitSize]; omega
  have he1 : Val.envBitSize e1 ≤ 8 * M + 5 := by simp only [e1, Val.envBitSize, Val.bitSize]; omega
  have he2 : Val.envBitSize e2 ≤ 9 * M + 6 := by simp only [e2, Val.envBitSize, Val.bitSize]; omega
  have he3 : Val.envBitSize e3 ≤ 10 * M + 7 := by simp only [e3, Val.envBitSize, Val.bitSize]; omega
  have he4 : Val.envBitSize e4 ≤ 11 * M + 8 := by simp only [e4, Val.envBitSize, Val.bitSize]; omega
  have he5 : Val.envBitSize e5 ≤ 11 * M + 13 := by simp only [e5, Val.envBitSize, Val.bitSize]; omega
  have he6 : Val.envBitSize e6 ≤ 11 * M + 14 := by simp only [e6, Val.envBitSize, Val.bitSize]; omega
  have he7 : Val.envBitSize e7 ≤ 11 * M + 15 := by simp only [e7, Val.envBitSize, Val.bitSize]; omega
  have hsq16 : (rem2.size + 5 + 2) ^ 2 ≤ 25 * (M * M) :=
    sq_coef_le 5 M (by clear * - hM hsz_r2; omega : _ ≤ 5 * M)
  have hB1 : Bounded (.fst (.var 1)) env0 (.nat rem) (6 * M) (16 * M) :=
    (Bounded.fst (Bounded.var (env := env0) (k := 1) (v := .pair (.nat rem) (.bits wires)) rfl)).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hB2 : Bounded (.snd (.var 2)) e1 (.bits wires) (6 * M) (16 * M) :=
    (Bounded.snd (Bounded.var (env := e1) (k := 2) (v := .pair (.nat rem) (.bits wires)) rfl)).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hB3 := bDivVarM (aI := 1) (bI := wPos + 2) (env := e2) rfl hwPos hM hrem hW hsz_r1 (S := 20 * M)
    (by clear * - he2 hM; omega)
  have hB4 := bDivVarM (aI := 0) (bI := wPos + 3) (env := e3) rfl hwPos hM hsz_r1 hW hsz_r2 (S := 22 * M)
    (by clear * - he3 hM; omega)
  have hB5 : Bounded (.mod (.var 0) (.constNat 16)) e4 (.nat op) (36 * (M * M)) (24 * M) :=
    (Bounded.mod (Bounded.var (env := e4) (k := 0) (v := .nat rem2) rfl) (Bounded.constNat 16 e4)).mono
      (by simp only [Val.bitSize, hsz16]; clear * - hsq16 hsz_r2 hMM h2M h4M2; omega)
      (by have hop' : (rem2 % 16).size ≤ 4 := hsz_op
          simp only [Val.bitSize, hsz16]; clear * - he4 hop' hsz_r2 hM; omega)
  have hB6 := bBitAtModVar (wI := 3) (aI := 2) (bI := wPos + 5) (env := e5) rfl rfl hwPos hM
    hwl hsz_r1 hW hsz_m2 (by clear * - he5 hM; omega)
  have hB7 := bBitAtModVar (wI := 4) (aI := 5) (bI := wPos + 6) (env := e6) rfl rfl hwPos hM
    hwl hrem hW hsz_m1 (by clear * - he6 hM; omega)
  have hB_r3 : Bounded (.div (.var 3) (.constNat 16)) e7 (.nat rem3) (36 * (M * M)) (28 * M) :=
    (Bounded.div (Bounded.var (env := e7) (k := 3) (v := .nat rem2) rfl) (Bounded.constNat 16 e7)).mono
      (by simp only [Val.bitSize, hsz16]; omega)
      (by have : (rem2 / 16).size ≤ M := hsz_r3; simp only [Val.bitSize, hsz16]; omega)
  have hB_op : Bounded evalB2OpProg e7 (.bool (evalB2OpCode op a b)) 256 (30 * M) :=
    (evalB2OpProg_bounded a b op e4 (15 * M) (by omega) hop_lt (by omega)).mono (by omega) (by omega)
  have hpair := Bounded.mkPair hB_r3
    (Bounded.appendBit (Bounded.var (env := e7) (k := 5) (v := .bits wires) rfl) hB_op)
  have hpair' : Bounded (.mkPair (.div (.var 3) (.constNat 16))
      (.appendBit (.var 5) evalB2OpProg)) e7
      (.pair (.nat rem3) (.bits (wires ++ [evalB2OpCode op a b]))) (40 * (M * M) + 300) (33 * M) :=
    hpair.mono (by simp only [Val.bitSize]; omega)
      (by simp only [Val.bitSize, List.length_append, List.length_singleton]; omega)
  exact (Bounded.letIn hB1 (Bounded.letIn hB2 (Bounded.letIn hB3 (Bounded.letIn hB4
    (Bounded.letIn hB5 (Bounded.letIn hB6 (Bounded.letIn hB7 hpair'))))))).mono (by clear * - hMM h2M; omega)
    (by simp only [Nat.add_assoc, max_add_le_iff]; clear * - hM; repeat' apply And.intro <;> omega)

/-- Helper: `Bounded` specification for `evalB2Prog`. -/
private theorem evalB2Prog_bounded (xI idxI gI wI n G idx : Nat) (x : Prefix) (env : List Val)
    (M : Nat) (hM : 4 ≤ M)
    (hx : env.getD xI (.nat 0) = .bits x)
    (hidx : env.getD idxI (.nat 0) = .nat idx)
    (hg : env.getD gI (.nat 0) = .nat G)
    (hw : env.getD wI (.nat 0) = .nat (n + G))
    (hxlen : x.length = n) (hW_le : n + G ≤ M) (hidx_sz : idx.size ≤ M)
    (henv : Val.envBitSize env ≤ 2 * M) :
    Bounded (evalB2Prog xI idxI gI wI) env (.bool (evalB2Code n G idx x))
      (4096 * M ^ 3) (64 * M) := by
  set W := n + G; have hM_pos : 1 ≤ M := by clear * - hM; omega
  have h1M : 1 ≤ M * M := Nat.mul_pos hM_pos hM_pos; have hMM : M ≤ M * M := Nat.le_mul_of_pos_right M hM_pos
  have h4M : 4 * M ≤ M * M := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left M hM
  have h16M : 16 ≤ M * M := Nat.mul_le_mul hM hM; have hM23 : M * M ≤ M ^ 3 := mul_le_pow3 hM_pos
  have hM13 : M ≤ M ^ 3 := Nat.le_trans hMM hM23; have h13 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM_pos
  have hsz2 := nat_size_2; have hW_sz : W.size ≤ M := Nat.le_trans (nat_size_le_self W) hW_le
  have h2W_sz : (2 * W).size ≤ M + 1 := by
    have h1 : 2 * W < 2 ^ (M + 1) := by
      have : W < 2 ^ M := Nat.lt_of_le_of_lt hW_le Nat.lt_two_pow_self; rw [Nat.pow_succ]; omega
    exact Nat.size_le.mpr h1
  have h2W2_sz : (2 * W + 2).size ≤ M + 2 := by
    have h1 : 2 * W + 2 < 2 ^ (M + 2) := by
      have : W < 2 ^ M := Nat.lt_of_le_of_lt hW_le Nat.lt_two_pow_self; rw [Nat.pow_succ, Nat.pow_succ]; omega
    exact Nat.size_le.mpr h1
  set rem0 := idx / (2 * W + 2); have hrem0_sz : rem0.size ≤ M := Nat.le_trans (nat_div_size_le idx _) hidx_sz
  have hmul2W := bTwoWPlusTwo hw hM hW_sz h2W2_sz (S := 5 * M) (by clear * - henv hM; omega)
  have hrem0B : Bounded (.div (.var idxI) (.add (.mul (.constNat 2) (.var wI)) (.constNat 2)))
      env (.nat rem0) (40 * (M * M)) (6 * M) :=
    (Bounded.div (Bounded.var (env := env) (k := idxI) (v := .nat idx) hidx) hmul2W).mono
      (by have : (idx.size + (2 * W + 2).size + 2) ^ 2 ≤ 16 * (M * M) :=
            sq_coef_le 4 M (by clear * - hM hidx_sz h2W2_sz; omega : _ ≤ 4 * M)
          simp only [Val.bitSize]; clear * - this h1M h4M hidx_sz hMM; omega)
      (by have hrem0' : (idx / (2 * W + 2)).size ≤ M := hrem0_sz
          simp only [Val.bitSize]; clear * - hidx_sz hrem0' henv hM; omega)
  let env1 := Val.nat rem0 :: env
  have henv1 : Val.envBitSize env1 ≤ 4 * M := by simp only [env1, Val.envBitSize, Val.bitSize]; omega
  have hgB : Bounded (.var (gI + 1)) env1 (.nat G) (2 * M) (5 * M) :=
    (Bounded.var (env := env1) (k := gI + 1) (v := .nat G) hg).mono
      (by have : G.size ≤ M := Nat.le_trans (nat_size_le_self G) (by omega)
          simp only [Val.bitSize]; omega)
      (by have : G.size ≤ M := Nat.le_trans (nat_size_le_self G) (by omega)
          simp only [Val.bitSize]; omega)
  have hinitB : Bounded (.mkPair (.var 0) (.var (xI + 1))) env1 (.pair (.nat rem0) (.bits x))
      (4 * M) (6 * M) :=
    (Bounded.mkPair (Bounded.var (env := env1) (k := 0) (v := .nat rem0) rfl)
      (Bounded.var (env := env1) (k := xI + 1) (v := .bits x) hx)).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hloop := Bounded.loop (α := Nat × Prefix) (init := (rem0, x))
    (fun st => Val.pair (.nat st.1) (.bits st.2))
    (fun _ st => evalB2GateStep W st)
    (fun k st => st.1.size ≤ M ∧ st.2.length = n + k)
    (256 * (M * M) + 400) (40 * M) hgB hinitB
    ⟨hrem0_sz, by simp [hxlen]⟩ (by omega) (by simp only [Val.bitSize]; omega) (fun j st hj hinv => by
      rcases st with ⟨rem, wires⟩; rcases hinv with ⟨hrem_sz, hwl⟩; dsimp only at hrem_sz hwl
      have hwl_le : wires.length ≤ M := (by omega)
      have hj_sz : j.size ≤ M := Nat.le_trans (nat_size_le_self j) (by omega)
      have hnext_rem : (evalB2GateStep W (rem, wires)).1.size ≤ M := by
        dsimp only [evalB2GateStep]; exact Nat.le_trans (nat_div_size_le _ 16)
          (Nat.le_trans (nat_div_size_le _ W) (Nat.le_trans (nat_div_size_le _ W) hrem_sz))
      have hnext_wl : (evalB2GateStep W (rem, wires)).2.length = n + (j + 1) := by
        dsimp only [evalB2GateStep]; simp [hwl]; omega
      have hstep := evalB2GateBody_bounded (wI + 3) W rem wires j env1 M (by omega) hw
        hrem_sz hwl_le hW_sz hj_sz henv1
      exact ⟨⟨hnext_rem, hnext_wl⟩, hstep.mono (by omega) (by omega),
        by simp only [Val.bitSize]; omega⟩)
  set finalSt := (List.range G).foldl (fun st _ => evalB2GateStep W st) (rem0, x)
  have hfin_inv : finalSt.1.size ≤ M ∧ finalSt.2.length = n + G := by
    have hfold : ∀ k, (let st := (List.range k).foldl (fun st _ => evalB2GateStep W st) (rem0, x);
        st.1.size ≤ M ∧ st.2.length = n + k) := by
      intro k
      induction k with
      | zero => simp [hrem0_sz, hxlen]
      | succ k ih =>
        dsimp only at ih ⊢; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := (List.range k).foldl (fun st _ => evalB2GateStep W st) (rem0, x); dsimp only [evalB2GateStep]
        exact ⟨Nat.le_trans (nat_div_size_le _ 16)
          (Nat.le_trans (nat_div_size_le _ W) (Nat.le_trans (nat_div_size_le _ W) ih.1)),
          by simp only [List.length_append, List.length_singleton]; have := ih.2; omega⟩
    exact hfold G
  have hGmul : G * (256 * (M * M) + 400 + 1) ≤ 340 * M ^ 3 := by
    have h401 : 401 ≤ 84 * (M * M) := by
      have : 16 ≤ M * M := Nat.mul_le_mul hM hM
      clear * - this; omega
    have h1 : 256 * (M * M) + 400 + 1 ≤ 340 * (M * M) := by clear * - h401; omega
    calc G * (256 * (M * M) + 400 + 1) ≤ M * (340 * (M * M)) := Nat.mul_le_mul (by omega) h1
      _ = 340 * M ^ 3 := by rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
  have hloop' : Bounded (.loop (.var (gI + 1)) (.mkPair (.var 0) (.var (xI + 1))) (evalB2GateBody (wI + 3)))
      env1 (.pair (.nat finalSt.1) (.bits finalSt.2)) (360 * M ^ 3) (44 * M) :=
    hloop.mono (by omega) (by omega)
  let env2 := Val.pair (.nat finalSt.1) (.bits finalSt.2) :: env1; let env3 := Val.bits finalSt.2 :: env2
  have henv2 : Val.envBitSize env2 ≤ 7 * M := by simp only [env2, Val.envBitSize, Val.bitSize]; omega
  have henv3 : Val.envBitSize env3 ≤ 9 * M := by simp only [env3, Val.envBitSize, Val.bitSize]; omega
  have hsndB : Bounded (.snd (.var 0)) env2 (.bits finalSt.2) (4 * M) (10 * M) :=
    (Bounded.snd (Bounded.var (env := env2) (k := 0) (v := .pair (.nat finalSt.1) (.bits finalSt.2)) rfl)).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  set oCode := idx % (2 * W + 2); have ho_sz : oCode.size ≤ M := Nat.le_trans (nat_mod_size_le idx _) hidx_sz
  have hmul2W3 := bTwoWPlusTwo (env := env3) (wI := wI + 3) hw hM hW_sz h2W2_sz (S := 12 * M)
    (by clear * - henv3 hM; omega)
  have hoB : Bounded (.mod (.var (idxI + 3)) (.add (.mul (.constNat 2) (.var (wI + 3))) (.constNat 2)))
      env3 (.nat oCode) (40 * (M * M)) (14 * M) :=
    (Bounded.mod (Bounded.var (env := env3) (k := idxI + 3) (v := .nat idx) hidx) hmul2W3).mono
      (by have : (idx.size + (2 * W + 2).size + 2) ^ 2 ≤ 16 * (M * M) :=
            sq_coef_le 4 M (by clear * - hM hidx_sz h2W2_sz; omega : _ ≤ 4 * M)
          simp only [Val.bitSize]; clear * - this h1M h4M hidx_sz hMM; omega)
      (by have ho' : (idx % (2 * W + 2)).size ≤ M := ho_sz
          simp only [Val.bitSize]; clear * - hidx_sz ho' henv3 hM; omega)
  have houtB : Bounded evalB2OutProg (Val.nat oCode :: Val.bits finalSt.2 :: env2)
      (.bool (evalB2OutCode oCode finalSt.2)) (192 * ((7 * M) * (7 * M))) (4 * (7 * M) + 16) :=
    evalB2OutProg_bounded oCode finalSt.2 env2 (7 * M) (by clear * - hM; omega) (by clear * - ho_sz hM; omega)
      (by clear * - hfin_inv hW_le; omega) henv2
  have houtB' : Bounded evalB2OutProg (Val.nat oCode :: env3) (.bool (evalB2OutCode oCode finalSt.2))
      (2400 * M ^ 3) (32 * M) := by
    have h7 : 192 * ((7 * M) * (7 * M)) ≤ 2400 * M ^ 3 := by
      have h4M3 : 4 * (M * M) ≤ M ^ 3 := by
        rw [Nat.pow_succ, Nat.mul_comm (M ^ 2), Nat.pow_two]; exact Nat.mul_le_mul_right _ hM
      calc 192 * ((7 * M) * (7 * M))
          = (192 * (7 * 7)) * (M * M) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ = 2352 * (4 * (M * M)) := by rw [show (192 : Nat) * (7 * 7) = 2352 * 4 by decide, Nat.mul_assoc]
        _ ≤ 2352 * M ^ 3 := Nat.mul_le_mul_left 2352 h4M3
        _ ≤ 2400 * M ^ 3 := Nat.mul_le_mul_right _ (by decide)
    exact houtB.mono h7 (by clear * - hM; omega)
  exact (Bounded.letIn hrem0B (Bounded.letIn hloop' (Bounded.letIn hsndB (Bounded.letIn hoB houtB')))).mono
    (by clear * - hM13 hM23 h13; omega)
    (by simp only [Nat.add_assoc, max_add_le_iff]; clear * - hM; repeat' apply And.intro <;> omega)

/-- Helper: `Bounded` specification for `circuitAgreesProg`. -/
private theorem circuitAgreesProg_bounded (idxI rI stI gI wI wfI n G idx r : Nat) (w : Prefix)
    (env : List Val) (M : Nat) (hM : 4 ≤ M)
    (hidx : env.getD idxI (.nat 0) = .nat idx)
    (hr : env.getD rI (.nat 0) = .nat r)
    (hst : env.getD stI (.nat 0) = .nat (sliceStart n))
    (hg : env.getD gI (.nat 0) = .nat G)
    (hw : env.getD wI (.nat 0) = .nat (n + G))
    (hwf : env.getD wfI (.nat 0) = .bits w)
    (hr_le : r ≤ 2 ^ n) (hW_le : n + G ≤ M) (hsn : sliceStart n + r ≤ M)
    (hwlen : w.length ≤ M) (hidx_sz : idx.size ≤ M) (henv : Val.envBitSize env ≤ 2 * M) :
    Bounded (circuitAgreesProg idxI rI stI gI wI wfI) env
      (.bool (circuitAgreesSlice n G idx r w)) (2 ^ 20 * M ^ 4) (512 * M) := by
  have hM_pos : 1 ≤ M := (by clear * - hM; omega); have hMM : M ≤ M * M := Nat.le_mul_of_pos_right M hM_pos
  have hM23 : M * M ≤ M ^ 3 := mul_le_pow3 hM_pos; have hM34 : M ^ 3 ≤ M ^ 4 := pow3_le_pow4 hM_pos
  have hM13 : M ≤ M ^ 3 := Nat.le_trans hMM hM23; have hM14 : M ≤ M ^ 4 := Nat.le_trans hM13 hM34
  have h13 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM_pos; have h14 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM_pos
  have hr_M : r ≤ M := (by omega); have hr_sz : r.size ≤ M := Nat.le_trans (nat_size_le_self r) hr_M
  have hst_sz : (sliceStart n).size ≤ M := Nat.le_trans (nat_size_le_self _) (by omega)
  have hrB : Bounded (.var rI) env (.nat r) (2 * M) (4 * M) :=
    (Bounded.var (env := env) (k := rI) (v := .nat r) hr).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hiB : Bounded (.constBool true) env (.bool true) 2 (4 * M) :=
    (Bounded.constBool true env).mono (by omega) (by omega)
  have hloop : Bounded (circuitAgreesProg idxI rI stI gI wI wfI) env
      (.bool (circuitAgreesSlice n G idx r w))
      (2 * M + 2 + 2 + r * (2 ^ 19 * M ^ 3 - 1 + 1)) (max (480 * M) (Val.envBitSize env) + 1) :=
    Bounded.loop (α := Bool) (init := true) Val.bool
    (fun j ok => if ok then evalB2Code n G idx (natToWord (sliceStart n + j)) ==
        w.getD (sliceStart n + j) false else false)
    (fun _ _ => True) (2 ^ 19 * M ^ 3 - 1) (480 * M) hrB hiB trivial (by omega)
    (by simp only [Val.bitSize]; omega) (fun j ok hj _ => by
      have hj_sz : j.size ≤ M := Nat.le_trans (nat_size_le_self j) (by omega)
      have hsj_le : sliceStart n + j < sliceStart (n + 1) := by
        dsimp only [sliceStart]; rw [Nat.pow_succ]; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
      have hsj_sz : (sliceStart n + j).size ≤ M := Nat.le_trans (nat_size_le_self _) (by omega)
      have hxlen : (natToWord (sliceStart n + j)).length = n := natToWord_length_of_slice (by omega) hsj_le
      let envJ := Val.nat j :: Val.bool ok :: env
      have henvJ : Val.envBitSize envJ ≤ 3 * M + 3 := by simp only [envJ, Val.envBitSize, Val.bitSize]; omega
      have hokB : Bounded (.var 1) envJ (.bool ok) 4 (4 * M) :=
        (Bounded.var (env := envJ) (k := 1) (v := .bool ok) rfl).mono
          (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
      refine ⟨trivial, ?_, by simp only [Val.bitSize]; omega⟩
      refine (Bounded.ite hokB (v := .bool (if ok then evalB2Code n G idx (natToWord (sliceStart n + j)) ==
          w.getD (sliceStart n + j) false else false))
        (tt := 320000 * M ^ 3) (st := 460 * M) (te := 2) (se := 4 * M)
        (fun htrue => ?_) (fun hfalse => ?_)).mono (by omega) (by omega)
      · simp only [htrue, ↓reduceIte]
        have haddB : Bounded (.add (.var (stI + 2)) (.var 0)) envJ (.nat (sliceStart n + j))
            (6 * M) (6 * M) :=
          (Bounded.add (Bounded.var (env := envJ) (k := stI + 2) (v := .nat (sliceStart n)) hst)
            (Bounded.var (env := envJ) (k := 0) (v := .nat j) rfl)).mono
            (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
        have hnwB : Bounded (.natToWordE (.add (.var (stI + 2)) (.var 0))) envJ
            (.bits (natToWord (sliceStart n + j))) (10 * M) (8 * M) :=
          (Bounded.natToWordE haddB).mono (by omega) (by omega)
        let envX := Val.bits (natToWord (sliceStart n + j)) :: envJ
        have henvX : Val.envBitSize envX ≤ 2 * (4 * M) := by simp only [envX, Val.envBitSize, Val.bitSize]; omega
        have hevalB : Bounded (evalB2Prog 0 (idxI + 3) (gI + 3) (wI + 3)) envX
            (.bool (evalB2Code n G idx (natToWord (sliceStart n + j))))
            (4096 * (4 * M) ^ 3) (64 * (4 * M)) :=
          evalB2Prog_bounded 0 (idxI + 3) (gI + 3) (wI + 3) n G idx (natToWord (sliceStart n + j))
            envX (4 * M) (by omega) rfl hidx hg hw hxlen (by omega) (by omega) henvX
        have haddX : Bounded (.add (.var (stI + 3)) (.var 1)) envX (.nat (sliceStart n + j))
            (6 * M) (10 * M) :=
          (Bounded.add (Bounded.var (env := envX) (k := stI + 3) (v := .nat (sliceStart n)) hst)
            (Bounded.var (env := envX) (k := 1) (v := .nat j) rfl)).mono
            (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
        have hbitX : Bounded (.bitAt (.var (wfI + 3)) (.add (.var (stI + 3)) (.var 1))) envX
            (.bool (w.getD (sliceStart n + j) false)) (12 * M) (12 * M) :=
          (Bounded.bitAt (Bounded.var (env := envX) (k := wfI + 3) (v := .bits w) hwf) haddX).mono
            (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
        have h4096 : 4096 * (4 * M) ^ 3 = 262144 * M ^ 3 := by
          rw [Nat.mul_pow, show (4 : Nat) ^ 3 = 64 by decide, Nat.mul_left_comm, ← Nat.mul_assoc]
        have heqB : Bounded (.eqBool (evalB2Prog 0 (idxI + 3) (gI + 3) (wI + 3))
            (.bitAt (.var (wfI + 3)) (.add (.var (stI + 3)) (.var 1)))) envX
            (.bool (evalB2Code n G idx (natToWord (sliceStart n + j)) == w.getD (sliceStart n + j) false))
            (280000 * M ^ 3) (300 * M) :=
          (Bounded.eqBool hevalB hbitX).mono (by rw [h4096]; clear * - hM13 h13; omega) (by clear * - henvX hM; omega)
        exact (Bounded.letIn hnwB heqB).mono (by clear * - hM13 h13; omega) (by clear * - hM; omega)
      · simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact (Bounded.constBool false envJ).mono (by omega) (by omega))
  have hrmul : r * (2 ^ 19 * M ^ 3 - 1 + 1) ≤ 2 ^ 19 * M ^ 4 := by
    have : 2 ^ 19 * M ^ 3 - 1 + 1 = 2 ^ 19 * M ^ 3 := (by clear * - h13; omega); rw [this]
    calc r * (2 ^ 19 * M ^ 3) ≤ M * (2 ^ 19 * M ^ 3) := Nat.mul_le_mul_right _ hr_M
      _ = 2 ^ 19 * M ^ 4 := by rw [Nat.pow_succ M 3, Nat.mul_left_comm M (2 ^ 19), Nat.mul_comm M (M ^ 3)]
  exact hloop.mono (by omega) (by omega)

/-- Helper: `Bounded` specification for `aliveB2Prog`. -/
private theorem aliveB2Prog_bounded (cI rI stI gI wI wfI n G r : Nat) (w : Prefix)
    (env : List Val) (M : Nat) (hM : 4 ≤ M)
    (hc : env.getD cI (.nat 0) = .nat (circuitCount n G))
    (hr : env.getD rI (.nat 0) = .nat r)
    (hst : env.getD stI (.nat 0) = .nat (sliceStart n))
    (hg : env.getD gI (.nat 0) = .nat G)
    (hw : env.getD wI (.nat 0) = .nat (n + G))
    (hwf : env.getD wfI (.nat 0) = .bits w)
    (hC_le : circuitCount n G ≤ 2 ^ M)
    (hr_le : r ≤ 2 ^ n) (hW_le : n + G ≤ M) (hsn : sliceStart n + r ≤ M)
    (hwlen : w.length ≤ M) (henv : Val.envBitSize env ≤ 2 * M) :
    Bounded (aliveB2Prog cI rI stI gI wI wfI) env (.nat (aliveB2 n G r w))
      (2 ^ 29 * (circuitCount n G + 1) * M ^ 4) (2048 * M) := by
  set C := circuitCount n G; have hM_pos : 1 ≤ M := (by omega); have hM4 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM_pos
  have hM14 : M ≤ M ^ 4 := Nat.le_trans (Nat.le_mul_of_pos_right M hM_pos) (pow2_le_pow4 hM_pos)
  have hsz0 := nat_size_0; have hsz1 := nat_size_1; have hC_sz : C.size ≤ M + 1 := nat_size_of_le_pow hC_le
  have hcB : Bounded (.var cI) env (.nat C) (2 * M) (4 * M) :=
    (Bounded.var (env := env) (k := cI) (v := .nat C) hc).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hiB : Bounded (.constNat 0) env (.nat 0) 4 (4 * M) :=
    (Bounded.constNat 0 env).mono (by simp only [hsz0]; omega) (by simp only [hsz0]; omega)
  have hloop := Bounded.loop (α := Nat) Val.nat
    (fun idx acc => if circuitAgreesSlice n G idx r w then acc + 1 else acc)
    (fun idx acc => acc ≤ idx) (2 ^ 29 * M ^ 4 - 1) (1800 * M) hcB hiB (le_refl 0) (by omega)
    (by simp only [Val.bitSize, hsz0]; omega) (fun idx acc hidx_lt hacc => by
      have hidx_sz : idx.size ≤ M := Nat.size_le.mpr (Nat.lt_of_lt_of_le hidx_lt hC_le)
      have hacc_sz : acc.size ≤ M := Nat.size_le.mpr (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hacc hidx_lt) hC_le)
      have hacc1_sz : (acc + 1).size ≤ M + 1 :=
        Nat.size_le.mpr (Nat.lt_of_le_of_lt (by omega : acc + 1 ≤ C)
          (Nat.lt_of_le_of_lt hC_le (Nat.pow_lt_pow_right (by decide) (by omega))))
      let envJ := Val.nat idx :: Val.nat acc :: env
      have henvJ : Val.envBitSize envJ ≤ 2 * (3 * M) := by simp only [envJ, Val.envBitSize, Val.bitSize]; omega
      have hagB : Bounded (circuitAgreesProg 0 (rI + 2) (stI + 2) (gI + 2) (wI + 2) (wfI + 2)) envJ
          (.bool (circuitAgreesSlice n G idx r w)) (2 ^ 20 * (3 * M) ^ 4) (512 * (3 * M)) :=
        circuitAgreesProg_bounded 0 (rI + 2) (stI + 2) (gI + 2) (wI + 2) (wfI + 2) n G idx r w
          envJ (3 * M) (by omega) rfl hr hst hg hw hwf hr_le (by omega) (by omega) (by omega)
          (by omega) henvJ
      have h34 : 2 ^ 20 * (3 * M) ^ 4 = 81 * 2 ^ 20 * M ^ 4 := by rw [Nat.mul_pow, Nat.mul_left_comm, ← Nat.mul_assoc]
      have hbody : Bounded (.ite (circuitAgreesProg 0 (rI + 2) (stI + 2) (gI + 2) (wI + 2) (wfI + 2))
          (.add (.var 1) (.constNat 1)) (.var 1)) envJ
          (.nat (if circuitAgreesSlice n G idx r w then acc + 1 else acc))
          (2 ^ 29 * M ^ 4 - 1) (1800 * M) := by
        refine (Bounded.ite hagB (v := .nat (if circuitAgreesSlice n G idx r w then acc + 1 else acc))
          (tt := 6 * M) (st := 10 * M) (te := 2 * M) (se := 10 * M) (fun ht => ?_) (fun hf => ?_)).mono
          (by rw [h34]; clear * - hM14 hM4; omega) (by clear * - hM_pos; omega)
        · simp only [ht, ↓reduceIte]
          exact (Bounded.add (Bounded.var (env := envJ) (k := 1) (v := .nat acc) rfl)
            (Bounded.constNat 1 envJ)).mono (by simp only [Val.bitSize, hsz1]; clear * - hacc1_sz hacc_sz hM; omega)
            (by simp only [Val.bitSize, hsz1]; clear * - henvJ hacc_sz hacc1_sz hM; omega)
        · simp only [hf, Bool.false_eq_true, ↓reduceIte]
          exact (Bounded.var (env := envJ) (k := 1) (v := .nat acc) rfl).mono
            (by simp only [Val.bitSize]; clear * - hacc_sz hM; omega)
            (by simp only [Val.bitSize]; clear * - henvJ hacc_sz hM; omega)
      have hsz_next : (if circuitAgreesSlice n G idx r w then acc + 1 else acc).size ≤ M + 1 := by split_ifs <;> omega
      exact ⟨by split_ifs <;> omega, hbody, by simp only [Val.bitSize]; clear * - hsz_next hM_pos; omega⟩)
  have hCmul : C * (2 ^ 29 * M ^ 4 - 1 + 1) + (2 * M + 4 + 2) ≤ 2 ^ 29 * (C + 1) * M ^ 4 := by
    have : 2 ^ 29 * M ^ 4 - 1 + 1 = 2 ^ 29 * M ^ 4 := (by clear * - hM4; omega); rw [this]
    have h1 : 2 ^ 29 * (C + 1) * M ^ 4 = C * (2 ^ 29 * M ^ 4) + 2 ^ 29 * M ^ 4 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_comm (2 ^ 29) C, Nat.mul_assoc]
    clear * - h1 hM14 hM4; omega
  exact hloop.mono (by clear * - hCmul; omega) (by clear * - henv hM_pos; omega)

/-- Helper: `Bounded` specification for `circuitCountProg`. -/
private theorem circuitCountProg_bounded (gI wI n G : Nat) (env : List Val) (M : Nat) (hM : 4 ≤ M)
    (hg : env.getD gI (.nat 0) = .nat G) (hw : env.getD wI (.nat 0) = .nat (n + G))
    (hW_pos : 1 ≤ n + G) (hW_le : n + G ≤ M) (hC_le : circuitCount n G ≤ 2 ^ M) (henv : Val.envBitSize env ≤ 4 * M) :
    Bounded (circuitCountProg gI wI) env (.nat (circuitCount n G)) (128 * (M * M)) (20 * M) := by
  set W := n + G; set B := 16 * W * W; have hM_pos : 1 ≤ M := (by clear * - hM; omega)
  have hMM : M ≤ M * M := Nat.le_mul_of_pos_right M hM_pos
  have h4M : 4 * M ≤ M * M := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left M hM
  have h16M : 16 ≤ M * M := Nat.mul_le_mul hM hM
  have h1M : 1 ≤ M * M := Nat.mul_pos hM_pos hM_pos; have hsz2 := nat_size_2; have hsz16 := nat_size_16
  have hW_sz : W.size ≤ M := Nat.le_trans (nat_size_le_self W) hW_le
  have hG_sz : G.size ≤ M := Nat.le_trans (nat_size_le_self G) (by omega)
  have h2W2_le : 2 * W + 2 ≤ circuitCount n G := by
    dsimp only [circuitCount]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) hW_pos) hW_pos))
  have hBG_le : B ^ G ≤ circuitCount n G := by dsimp only [circuitCount, B]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hC_sz : (circuitCount n G).size ≤ M + 1 := nat_size_of_le_pow hC_le
  have h2W2_sz : (2 * W + 2).size ≤ M + 1 := Nat.le_trans (Nat.size_le_size h2W2_le) hC_sz
  have h2W_sz : (2 * W).size ≤ M + 1 := Nat.le_trans (Nat.size_le_size (by omega : 2 * W ≤ 2 * W + 2)) h2W2_sz
  have hBG_sz : (B ^ G).size ≤ M + 1 := Nat.le_trans (Nat.size_le_size hBG_le) hC_sz
  have h16W_sz : (16 * W).size ≤ M + 5 := by
    have : 16 * W < 2 ^ (M + 5) := by
      have h1 : W < 2 ^ M := Nat.lt_of_le_of_lt hW_le Nat.lt_two_pow_self
      rw [Nat.pow_add, show (2 : Nat) ^ 5 = 32 by decide]; omega
    exact Nat.size_le.mpr this
  have hB_sz : B.size ≤ 2 * M + 5 := by
    have : 16 * W * W < 2 ^ (2 * M + 5) := by
      have h1 : W < 2 ^ M := Nat.lt_of_le_of_lt hW_le Nat.lt_two_pow_self
      have h2 : W * W < 2 ^ (2 * M) := by rw [show 2 * M = M + M by omega, Nat.pow_add]; exact Nat.mul_lt_mul'' h1 h1
      have h3 : 16 * W * W = 16 * (W * W) := Nat.mul_assoc 16 W W
      rw [h3, Nat.pow_add, show (2 : Nat) ^ 5 = 32 by decide]; omega
    exact Nat.size_le.mpr this
  have h1 := bTwoWPlusTwo hw hM hW_sz (Nat.le_trans h2W2_sz (by omega)) (S := 8 * M) (by clear * - henv hM; omega)
  have hB_expr : Bounded (.mul (.mul (.constNat 16) (.var wI)) (.var wI)) env (.nat B)
      (40 * (M * M)) (12 * M) := by
    have h16 := (Bounded.mul (Bounded.constNat 16 env) (Bounded.var (env := env) (k := wI) (v := .nat W) hw)).mono
      (by have : (5 + W.size + 2) ^ 2 ≤ 9 * (M * M) := sq_coef_le 3 M (by clear * - hM hW_sz; omega : _ ≤ 3 * M)
          simp only [Val.bitSize, hsz16]; clear * - this h4M h16M h1M hMM hW_sz; omega : _ ≤ 14 * (M * M))
      (by simp only [Val.bitSize, hsz16]; clear * - hW_sz h16W_sz henv hM; omega : _ ≤ 8 * M)
    exact (Bounded.mul h16 (Bounded.var (env := env) (k := wI) (v := .nat W) hw)).mono
      (by have : ((16 * W).size + W.size + 2) ^ 2 ≤ 16 * (M * M) :=
            sq_coef_le 4 M (by clear * - hM h16W_sz hW_sz; omega : _ ≤ 4 * M)
          simp only [Val.bitSize]; clear * - this h4M h16M h1M hMM h16W_sz hW_sz; omega)
      (by have hB' : (16 * W * W).size ≤ 2 * M + 5 := hB_sz
          simp only [Val.bitSize]; clear * - hW_sz hB' henv hM; omega)
  have hpowB : Bounded (.pow (.mul (.mul (.constNat 16) (.var wI)) (.var wI)) (.var gI)) env (.nat (B ^ G))
      (56 * (M * M)) (15 * M) :=
    (Bounded.pow hB_expr (Bounded.var (env := env) (k := gI) (v := .nat G) hg)).mono
      (by have : (G + 1) * ((B ^ G).size + 2) ≤ (2 * 2) * (M * M) :=
            mul_sq_coef 2 2 M (by clear * - hM hW_le; omega) (by clear * - hM hBG_sz; omega)
          simp only [Val.bitSize]; clear * - this hG_sz h1M hMM; omega)
      (by simp only [Val.bitSize]; clear * - hBG_sz hG_sz henv hM; omega)
  exact (Bounded.mul h1 hpowB).mono
    (by have : ((2 * W + 2).size + (B ^ G).size + 2) ^ 2 ≤ 16 * (M * M) :=
          sq_coef_le 4 M (by clear * - hM h2W2_sz hBG_sz; omega : _ ≤ 4 * M)
        clear * - this h1M; omega)
    (by have : ((2 * W + 2) * B ^ G).size ≤ M + 1 := hC_sz
        clear * - this henv hM; omega)

/-! ### Unified `ResExpr` Realizations for `sizeB2Avoid` and `sizeB2Comp` -/

/-- Majority-vote loop body for `sizeB2AvoidProg` inside `env = [j, acc, C, W, G, u, st, p, n, i, w]`. -/
private def sizeB2AvoidBody : ResExpr :=
  .letIn (.add (.var 0) (.constNat 1))
    (.letIn (.appendBit (.var 2) (.constBool false))
      (.letIn (aliveB2Prog 4 1 8 6 5 0)
        (.letIn (.appendBit (.var 4) (.constBool true))
          (.letIn (aliveB2Prog 6 3 10 8 7 0)
            (.appendBit (.var 6) (.leNat (.var 0) (.var 2)))))))

/-- `ResExpr` realizing `sizeB2Avoid gfn` given `gProg` evaluating `gfn n` from `var 0 = n`. -/
private def sizeB2AvoidProg (gProg : ResExpr) : ResExpr :=
  .letIn (.add (.bitsLen (.natToWordE (.add (.add (.var 0) (.bitsLen (.var 1))) (.constNat 1)))) (.constNat 6))
    (.letIn (.pow (.constNat 2) (.var 0))
      (.letIn (.sub (.var 0) (.constNat 1))
        (.letIn (.appendRep (.var 4) (.sub (.var 0) (.bitsLen (.var 4))) (.constBool false))
          (.letIn (.letIn (.var 3) gProg)
            (.ite (.leNat (.var 0) (.div (.var 3) (.mul (.constNat 8) (.var 4))))
              (.letIn (.add (.var 4) (.var 0))
                (.letIn (circuitCountProg 1 0)
                  (.loop (.var 5) (.var 3) sizeB2AvoidBody)))
              (.appendBit (.var 1) (.constBool false)))))))

/-- Helper: `Bounded` specification for one iteration of `sizeB2AvoidBody`. -/
private theorem sizeB2AvoidBody_bounded (n G C p st j K : Nat) (acc u w : Prefix) (i : Nat)
    (hK : 2 ≤ K) (hW : n + G ≤ 70 * K) (hp : p ≤ 64 * K) (hp_eq : p = 2 ^ n) (hst : st = p - 1)
    (hC_eq : C = circuitCount n G) (hC_le : C ≤ 2 ^ (64 * K)) (hj : j < p)
    (hacc_len : acc.length = st + j) (he7 : Val.envBitSize
      [Val.nat C, Val.nat (n + G), Val.nat G, Val.bits u, Val.nat st, Val.nat p, Val.nat n,
       Val.nat i, Val.bits w] ≤ 406 * K) :
    let c0 := aliveB2 n G (j + 1) (acc ++ [false]); let c1 := aliveB2 n G (j + 1) (acc ++ [true])
    let e7 := [Val.nat C, Val.nat (n + G), Val.nat G, Val.bits u, Val.nat st, Val.nat p,
      Val.nat n, Val.nat i, Val.bits w]
    Bounded sizeB2AvoidBody (Val.nat j :: Val.bits acc :: e7)
      (.bits (acc ++ [decide (c1 ≤ c0)])) (2 ^ 67 * ((C + 1) * K ^ 4) - 1) (2 ^ 21 * K) := by
  intro c0 c1 e7; have hsz1 := nat_size_1
  have hC_sz : C.size ≤ 64 * K + 1 := nat_size_of_le_pow hC_le
  have hj_sz : j.size ≤ 64 * K := Nat.le_trans (nat_size_le_self j) (by omega)
  have hr_sz : (j + 1).size ≤ 64 * K := Nat.le_trans (nat_size_le_self _) (by omega)
  have hc0_sz : c0.size ≤ 64 * K + 1 :=
    Nat.le_trans (Nat.size_le_size (by rw [hC_eq]; exact aliveB2_le_count _ _ _ _)) hC_sz
  have hc1_sz : c1.size ≤ 64 * K + 1 :=
    Nat.le_trans (Nat.size_le_size (by rw [hC_eq]; exact aliveB2_le_count _ _ _ _)) hC_sz
  let eL := Val.nat j :: Val.bits acc :: e7; let eR := Val.nat (j + 1) :: eL; let eA0 := Val.bits (acc ++ [false]) :: eR
  let eC0 := Val.nat c0 :: eA0; let eA1 := Val.bits (acc ++ [true]) :: eC0; let eC1 := Val.nat c1 :: eA1
  have he7' : Val.envBitSize e7 ≤ 406 * K := he7
  have heL : Val.envBitSize eL ≤ 600 * K := by simp only [eL, Val.envBitSize, Val.bitSize]; omega
  have heR : Val.envBitSize eR ≤ 666 * K := by simp only [eR, Val.envBitSize, Val.bitSize]; omega
  have heA0 : Val.envBitSize eA0 ≤ 796 * K := by
    simp only [eA0, Val.envBitSize, Val.bitSize, List.length_append, List.length_singleton]; omega
  have heC0 : Val.envBitSize eC0 ≤ 862 * K := by simp only [eC0, Val.envBitSize, Val.bitSize]; omega
  have heA1 : Val.envBitSize eA1 ≤ 992 * K := by
    simp only [eA1, Val.envBitSize, Val.bitSize, List.length_append, List.length_singleton]; omega
  have heC1 : Val.envBitSize eC1 ≤ 1060 * K := by simp only [eC1, Val.envBitSize, Val.bitSize]; omega
  have hBr : Bounded (.add (.var 0) (.constNat 1)) eL (.nat (j + 1)) (140 * K) (700 * K) :=
    (Bounded.add (Bounded.var (env := eL) (k := 0) (v := .nat j) rfl) (Bounded.constNat 1 eL)).mono
      (by simp only [Val.bitSize, hsz1]; omega) (by simp only [Val.bitSize, hsz1]; omega)
  have hBa0 : Bounded (.appendBit (.var 2) (.constBool false)) eR (.bits (acc ++ [false]))
      (260 * K) (850 * K) :=
    (Bounded.appendBit (Bounded.var (env := eR) (k := 2) (v := .bits acc) rfl)
      (Bounded.constBool false eR)).mono (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hBc0 : Bounded (aliveB2Prog 4 1 8 6 5 0) eA0 (.nat c0)
      (2 ^ 29 * (C + 1) * (500 * K) ^ 4) (2048 * (500 * K)) := by
    rw [hC_eq]
    exact aliveB2Prog_bounded 4 1 8 6 5 0 n G (j + 1) (acc ++ [false]) eA0 (500 * K) (by omega)
      (by rw [← hC_eq]; rfl) rfl (by simp only [sliceStart, ← hp_eq, ← hst]; rfl) rfl rfl rfl
      (by rw [← hC_eq]; exact Nat.le_trans hC_le (Nat.pow_le_pow_right (by decide) (by omega)))
      (by omega) (by omega) (by simp only [sliceStart, ← hp_eq]; omega)
      (by simp only [List.length_append, List.length_singleton]; omega) (by omega)
  have hBa1 : Bounded (.appendBit (.var 4) (.constBool true)) eC0 (.bits (acc ++ [true]))
      (260 * K) (1050 * K) :=
    (Bounded.appendBit (Bounded.var (env := eC0) (k := 4) (v := .bits acc) rfl)
      (Bounded.constBool true eC0)).mono (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hBc1 : Bounded (aliveB2Prog 6 3 10 8 7 0) eA1 (.nat c1)
      (2 ^ 29 * (C + 1) * (500 * K) ^ 4) (2048 * (500 * K)) := by
    rw [hC_eq]
    exact aliveB2Prog_bounded 6 3 10 8 7 0 n G (j + 1) (acc ++ [true]) eA1 (500 * K) (by omega)
      (by rw [← hC_eq]; rfl) rfl (by simp only [sliceStart, ← hp_eq, ← hst]; rfl) rfl rfl rfl
      (by rw [← hC_eq]; exact Nat.le_trans hC_le (Nat.pow_le_pow_right (by decide) (by omega)))
      (by omega) (by omega) (by simp only [sliceStart, ← hp_eq]; omega)
      (by simp only [List.length_append, List.length_singleton]; omega) (by omega)
  have hle : Bounded (.leNat (.var 0) (.var 2)) eC1 (.bool (decide (c1 ≤ c0))) (300 * K) (1100 * K) :=
    (Bounded.leNat (Bounded.var (env := eC1) (k := 0) (v := .nat c1) rfl)
      (Bounded.var (env := eC1) (k := 2) (v := .nat c0) rfl)).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have happ : Bounded (.appendBit (.var 6) (.leNat (.var 0) (.var 2))) eC1
      (.bits (acc ++ [decide (c1 ≤ c0)])) (600 * K) (1300 * K) :=
    (Bounded.appendBit (Bounded.var (env := eC1) (k := 6) (v := .bits acc) rfl) hle).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have h500 : 2 ^ 29 * (C + 1) * (500 * K) ^ 4 ≤ 2 ^ 65 * ((C + 1) * K ^ 4) := by
    have hpow : (500 : Nat) ^ 4 ≤ 2 ^ 36 := by decide
    calc 2 ^ 29 * (C + 1) * (500 * K) ^ 4
        = 2 ^ 29 * 500 ^ 4 * ((C + 1) * K ^ 4) := by
          rw [Nat.mul_pow, Nat.mul_assoc (2 ^ 29), Nat.mul_left_comm (C + 1) (500 ^ 4), ← Nat.mul_assoc (2 ^ 29)]
      _ ≤ 2 ^ 29 * 2 ^ 36 * ((C + 1) * K ^ 4) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = 2 ^ 65 * ((C + 1) * K ^ 4) := by rw [← Nat.pow_add]
  have hK4_ge : K ≤ (C + 1) * K ^ 4 := by
    have : K ≤ K ^ 4 := Nat.le_self_pow (by decide) K; exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (by omega))
  exact (Bounded.letIn hBr (Bounded.letIn hBa0 (Bounded.letIn hBc0 (Bounded.letIn hBa1
    (Bounded.letIn hBc1 happ))))).mono
    (by have hrem : 140 * K + 260 * K + 260 * K + 600 * K + 5 ≤ 2 ^ 65 * ((C + 1) * K ^ 4) :=
          le_two_pow_mul_of_ge16 (c := 1300) (by clear * - hK hK4_ge; omega) (by decide) (by decide)
        have hsum : 2 ^ 65 * ((C + 1) * K ^ 4) + 2 ^ 65 * ((C + 1) * K ^ 4) =
            2 ^ 66 * ((C + 1) * K ^ 4) := by rw [Nat.pow_succ]; omega
        have hpos : 1 ≤ 2 ^ 65 * ((C + 1) * K ^ 4) :=
          le_two_pow_mul_of_ge16 (c := 1) (by clear * - hK hK4_ge; omega) (by decide) (by decide)
        have h67 : 2 ^ 67 * ((C + 1) * K ^ 4) = 2 * (2 ^ 66 * ((C + 1) * K ^ 4)) := by rw [Nat.pow_succ]; omega
        generalize 2 ^ 65 * ((C + 1) * K ^ 4) = X at h500 hrem hsum hpos ⊢
        generalize 2 ^ 66 * ((C + 1) * K ^ 4) = Y at hsum h67 ⊢
        omega) (by simp only [Nat.add_assoc, max_add_le_iff]; clear * - hK; repeat' apply And.intro <;> omega)

/-- Helper: `Bounded` specification for the active (`G ≤ p / (8 * n)`) branch of `sizeB2AvoidProg`. -/
private theorem sizeB2AvoidTrue_bounded (n G p st K i : Nat) (u w : Prefix)
    (hK_pos : 2 ≤ K) (hn6 : 6 ≤ n) (hn_le : n ≤ 6 * K) (hp_eq : p = 2 ^ n) (hp_le : p ≤ 64 * K)
    (hst_eq : st = p - 1) (hu_len : u.length = st) (hG : G ≤ p / (8 * n))
    (he5 : Val.envBitSize [Val.nat G, Val.bits u, Val.nat st, Val.nat p, Val.nat n, Val.nat i, Val.bits w] ≤
      206 * K + G.size) :
    let C := circuitCount n G
    let e5 := [Val.nat G, Val.bits u, Val.nat st, Val.nat p, Val.nat n, Val.nat i, Val.bits w]
    Bounded (.letIn (.add (.var 4) (.var 0))
        (.letIn (circuitCountProg 1 0) (.loop (.var 5) (.var 3) sizeB2AvoidBody)))
      e5 (.bits ((List.range p).foldl (fun acc j =>
        let c0 := aliveB2 n G (j + 1) (acc ++ [false]); let c1 := aliveB2 n G (j + 1) (acc ++ [true])
        acc ++ [decide (c1 ≤ c0)]) u))
      (2 ^ 75 * ((C + 1) * K ^ 6)) (2 ^ 22 * K - 10) := by
  intro C e5; have hK_pow : ∀ a b, a ≤ b → K ^ a ≤ K ^ b := fun a b hab => Nat.pow_le_pow_right (by omega) hab
  have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K (by omega)
  have hK26 : K * K ≤ K ^ 6 := by rw [← Nat.pow_two]; exact hK_pow 2 6 (by decide)
  have hK56 : K ^ 5 ≤ K ^ 6 := hK_pow 5 6 (by decide)
  have hK2_6c : K * K ≤ (C + 1) * K ^ 6 := Nat.le_trans hK26 (Nat.le_mul_of_pos_left _ (by omega))
  have hG_le_p : G ≤ p := Nat.le_trans hG (Nat.div_le_self _ _)
  have hG_sz : G.size ≤ 64 * K := Nat.le_trans (nat_size_le_self G) (by omega)
  have hW_le : n + G ≤ 70 * K := (by omega)
  have hW_sz : (n + G).size ≤ 70 * K := Nat.le_trans (nat_size_le_self _) hW_le
  have hC_le_2p : C ≤ 2 ^ (64 * K) :=
    Nat.le_trans (circuitCount_le_two_pow_sub_quarter hn6 (by rwa [← hp_eq]))
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.sub_le _ _) (by omega)))
  have hC_sz : C.size ≤ 64 * K + 1 := nat_size_of_le_pow hC_le_2p
  have hsz_n : n.size ≤ 6 * K := Nat.le_trans (nat_size_le_self n) hn_le
  have hsz_p : p.size ≤ 64 * K := Nat.le_trans (nat_size_le_self p) hp_le
  have he5' : Val.envBitSize e5 ≤ 270 * K := by have : Val.envBitSize e5 ≤ 206 * K + G.size := he5; omega
  let e6 := Val.nat (n + G) :: e5; let e7 := Val.nat C :: e6
  have he6 : Val.envBitSize e6 ≤ 341 * K := by simp only [e6, Val.envBitSize, Val.bitSize]; omega
  have he7 : Val.envBitSize e7 ≤ 406 * K := by simp only [e7, Val.envBitSize, Val.bitSize]; omega
  have hBW : Bounded (.add (.var 4) (.var 0)) e5 (.nat (n + G)) (240 * K) (360 * K) :=
    (Bounded.add (Bounded.var (env := e5) (k := 4) (v := .nat n) rfl)
      (Bounded.var (env := e5) (k := 0) (v := .nat G) rfl)).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hBC : Bounded (circuitCountProg 1 0) e6 (.nat C) (128 * ((100 * K) * (100 * K))) (20 * (100 * K)) :=
    circuitCountProg_bounded 1 0 n G e6 (100 * K) (by omega) rfl rfl (by omega) (by omega)
      (Nat.le_trans hC_le_2p (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
  have hpB : Bounded (.var 5) e7 (.nat p) (128 * K) (420 * K) :=
    (Bounded.var (env := e7) (k := 5) (v := .nat p) rfl).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have huB : Bounded (.var 3) e7 (.bits u) (128 * K) (420 * K) :=
    (Bounded.var (env := e7) (k := 3) (v := .bits u) rfl).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hloop : Bounded (.loop (.var 5) (.var 3) sizeB2AvoidBody) e7
      (.bits ((List.range p).foldl (fun acc j =>
        let c0 := aliveB2 n G (j + 1) (acc ++ [false]); let c1 := aliveB2 n G (j + 1) (acc ++ [true])
        acc ++ [decide (c1 ≤ c0)]) u))
      (128 * K + 128 * K + 2 + p * (2 ^ 67 * ((C + 1) * K ^ 4) - 1 + 1))
      (max (2 ^ 21 * K) (Val.envBitSize e7) + 1) :=
    Bounded.loop (α := Prefix) (init := u) Val.bits
      (fun j acc =>
        let c0 := aliveB2 n G (j + 1) (acc ++ [false]); let c1 := aliveB2 n G (j + 1) (acc ++ [true])
        acc ++ [decide (c1 ≤ c0)])
      (fun j acc => acc.length = st + j)
      (2 ^ 67 * ((C + 1) * K ^ 4) - 1) (2 ^ 21 * K) hpB huB (by omega) (by omega)
      (by simp only [Val.bitSize]; omega) (fun j acc hj hacc_len =>
        ⟨by simp [hacc_len]; omega,
         sizeB2AvoidBody_bounded n G C p st j K acc u w i hK_pos hW_le hp_le hp_eq hst_eq rfl
           hC_le_2p hj hacc_len he7,
         by simp only [Val.bitSize, List.length_append, List.length_singleton]; omega⟩)
  have hpmul : p * (2 ^ 67 * ((C + 1) * K ^ 4) - 1 + 1) ≤ 2 ^ 73 * ((C + 1) * K ^ 6) := by
    have h1 : 1 ≤ (C + 1) * K ^ 4 := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    have h2 : 2 ^ 67 * ((C + 1) * K ^ 4) - 1 + 1 = 2 ^ 67 * ((C + 1) * K ^ 4) := (by clear * - h1; omega); rw [h2]
    calc p * (2 ^ 67 * ((C + 1) * K ^ 4))
        ≤ (64 * K) * (2 ^ 67 * ((C + 1) * K ^ 4)) := Nat.mul_le_mul_right _ hp_le
      _ = (2 ^ 6 * 2 ^ 67) * ((C + 1) * (K ^ 4 * K)) := by
        rw [show (64 : Nat) = 2 ^ 6 by decide, Nat.mul_assoc (2 ^ 6), Nat.mul_left_comm K (2 ^ 67),
          ← Nat.mul_assoc (2 ^ 6), Nat.mul_left_comm K (C + 1), Nat.mul_comm K (K ^ 4)]
      _ = 2 ^ 73 * ((C + 1) * K ^ 5) := by rw [← Nat.pow_add, ← Nat.pow_succ]
      _ ≤ 2 ^ 73 * ((C + 1) * K ^ 6) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK56)
  have h100 : 128 * ((100 * K) * (100 * K)) = 1280000 * (K * K) := by
    calc 128 * ((100 * K) * (100 * K)) = (128 * (100 * 100)) * (K * K) := by ac_rfl
      _ = 1280000 * (K * K) := by rw [show (128 : Nat) * (100 * 100) = 1280000 by decide]
  exact (Bounded.letIn hBW (Bounded.letIn hBC hloop)).mono
    (by rw [h100]
        have hrem : 240 * K + 1280000 * (K * K) + (128 * K + 128 * K + 2) + 2 ≤
            2 ^ 73 * ((C + 1) * K ^ 6) :=
          le_two_pow_mul_of_ge16 (c := 1300000) (by clear * - hK_pos hK12 hK2_6c; omega) (by decide) (by decide)
        have hsum1 := add_le_two_pow_succ_mul (e := 73) hpmul hrem
        have h75 : 2 ^ 75 * ((C + 1) * K ^ 6) = 2 * (2 ^ 74 * ((C + 1) * K ^ 6)) := by rw [Nat.pow_succ]; omega
        generalize 2 ^ 74 * ((C + 1) * K ^ 6) = B at hsum1 h75 ⊢; clear * - hsum1 h75; omega)
    (by simp only [Nat.add_assoc, max_add_le_iff]; clear * - he7 hK_pos; repeat' apply And.intro <;> omega)

/-- Unified `Bounded` specification for `sizeB2AvoidProg gProg`: yields exact space `O(i + |w| + sg n)`
(sufficient for `pspace`) and exact time `O((C_act + 1) * (i + |w|)^6 + tg n)` (sufficient for `p_2`). -/
private theorem sizeB2AvoidProg_bounded (gfn : Nat → Nat) (gProg : ResExpr) (tg sg : Nat → Nat)
    (hgProg : ∀ (n : Nat) (rest : List Val),
      Bounded gProg (Val.nat n :: rest) (.nat (gfn n)) (tg n) (Val.envBitSize rest + sg n))
    (i : Nat) (w : Prefix) :
    let n := (natToWord (i + w.length + 1)).length + 6; let K := i + w.length + 2
    let Cact := if gfn n ≤ 2 ^ n / (8 * n) then circuitCount n (gfn n) else 0
    Bounded (sizeB2AvoidProg gProg) [Val.nat i, Val.bits w] (.bits (sizeB2Avoid gfn i w))
      (2 ^ 77 * ((Cact + 1) * K ^ 6) + tg n + (gfn n).size ^ 2)
      (2 ^ 23 * K + sg n + 2 * (gfn n).size) := by
  intro n K Cact; set p := 2 ^ n; set st := p - 1; set u := w ++ List.replicate (st - w.length) false; set G := gfn n
  have hK_pos : 2 ≤ K := (by omega)
  have hK_pow : ∀ a b, a ≤ b → K ^ a ≤ K ^ b := fun a b hab => Nat.pow_le_pow_right (by omega) hab
  have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K (by omega)
  have hK16 : K ≤ K ^ 6 := by simpa using hK_pow 1 6 (by decide)
  have hK26 : K * K ≤ K ^ 6 := by rw [← Nat.pow_two]; exact hK_pow 2 6 (by decide)
  have h16 : 1 ≤ K ^ 6 := Nat.one_le_pow _ _ (by omega); have h12 : 1 ≤ K * K := Nat.mul_pos (by omega) (by omega)
  have hK2_V : K * K ≤ (Cact + 1) * K ^ 6 := Nat.le_trans hK26 (Nat.le_mul_of_pos_left _ (by omega))
  have h1_V : 1 ≤ (Cact + 1) * K ^ 6 := Nat.le_trans h16 (Nat.le_mul_of_pos_left _ (by omega))
  have hls := linearSliceIndex_spec i w.length; have hws0 := hls.1; have hp0_le := hls.2.2.1; have hn0_le := hls.2.2.2
  have hp_le : p ≤ 64 * K := by
    have : p = 32 * 2 ^ ((natToWord (i + w.length + 1)).length + 1) := by
      dsimp only [p, n]; rw [show (natToWord (i + w.length + 1)).length + 6 =
        ((natToWord (i + w.length + 1)).length + 1) + 5 by omega, Nat.pow_add,
        show (2 : Nat) ^ 5 = 32 by decide, Nat.mul_comm]
    omega
  have hn_le : n ≤ 6 * K := (by omega)
  have hws : w.length < st := by
    have : sliceStart ((natToWord (i + w.length + 1)).length + 1) ≤ st := by
      dsimp only [sliceStart, st, p, n]; exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
    omega
  have hu_len : u.length = st := by simp [u]; omega
  have hsz1 := nat_size_1; have hsz2 := nat_size_2; have hsz6 := nat_size_6; have hsz8 := nat_size_8
  have hsz_i : i.size ≤ K := Nat.le_trans (nat_size_le_self i) (by omega)
  have hsz_wl : w.length.size ≤ K := Nat.le_trans (nat_size_le_self w.length) (by omega)
  have hsz_iw : (i + w.length).size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
  have hsz_iw1 : (i + w.length + 1).size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
  have hnw_len : (natToWord (i + w.length + 1)).length ≤ K := (by omega)
  have hnw_sz : (natToWord (i + w.length + 1)).length.size ≤ K := Nat.le_trans (nat_size_le_self _) hnw_len
  have hsz_n : n.size ≤ 6 * K := Nat.le_trans (nat_size_le_self n) hn_le
  have hsz_p : p.size ≤ 64 * K := Nat.le_trans (nat_size_le_self p) hp_le; have hsz_2n : (2 ^ n).size ≤ 64 * K := hsz_p
  have hsz_st : st.size ≤ 64 * K := Nat.le_trans (nat_size_le_self st) (by omega)
  have hsz_pad : (st - w.length).size ≤ 64 * K := Nat.le_trans (nat_size_le_self _) (by omega)
  let e0 : List Val := [Val.nat i, Val.bits w]; let e1 : List Val := Val.nat n :: e0
  let e2 : List Val := Val.nat p :: e1; let e3 : List Val := Val.nat st :: e2; let e4 : List Val := Val.bits u :: e3
  let e5 : List Val := Val.nat G :: e4
  have he0 : Val.envBitSize e0 ≤ 3 * K := by simp only [e0, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
  have he1 : Val.envBitSize e1 ≤ 10 * K := by simp only [e1, Val.envBitSize, Val.bitSize]; omega
  have he2 : Val.envBitSize e2 ≤ 75 * K := by simp only [e2, Val.envBitSize, Val.bitSize]; omega
  have he3 : Val.envBitSize e3 ≤ 140 * K := by simp only [e3, Val.envBitSize, Val.bitSize]; omega
  have he4 : Val.envBitSize e4 ≤ 205 * K := by simp only [e4, Val.envBitSize, Val.bitSize]; omega
  have he5 : Val.envBitSize e5 ≤ 206 * K + G.size := by simp only [e5, Val.envBitSize, Val.bitSize]; omega
  have hB1 : Bounded (.add (.bitsLen (.natToWordE (.add (.add (.var 0) (.bitsLen (.var 1))) (.constNat 1))))
      (.constNat 6)) e0 (.nat n) (64 * K) (20 * K) := by
    have hlw := (Bounded.bitsLen (Bounded.var (env := e0) (k := 1) (v := .bits w) rfl)).mono
      (by simp only [Val.bitSize]; omega : _ ≤ 4 * K) (by simp only [Val.bitSize]; omega : _ ≤ 5 * K)
    have haiw := (Bounded.add (Bounded.var (env := e0) (k := 0) (v := .nat i) rfl) hlw).mono
      (by simp only [Val.bitSize]; omega : _ ≤ 8 * K) (by simp only [Val.bitSize]; omega : _ ≤ 7 * K)
    have ha0 := (Bounded.add haiw (Bounded.constNat 1 e0)).mono
      (by simp only [hsz1]; omega : _ ≤ 16 * K) (by simp only [hsz1]; omega : _ ≤ 9 * K)
    have hnw := (Bounded.natToWordE ha0).mono (by omega : _ ≤ 24 * K) (by omega : _ ≤ 12 * K)
    have hlnw := (Bounded.bitsLen hnw).mono (by omega : _ ≤ 32 * K) (by omega : _ ≤ 15 * K)
    have hsz_n' : ((natToWord (i + w.length + 1)).length + 6).size ≤ 6 * K := hsz_n
    exact (Bounded.add hlnw (Bounded.constNat 6 e0)).mono (by simp only [hsz6]; omega) (by simp only [hsz6]; omega)
  have hB2 : Bounded (.pow (.constNat 2) (.var 0)) e1 (.nat p) (1024 * (K * K)) (80 * K) :=
    (Bounded.pow (Bounded.constNat 2 e1) (Bounded.var (env := e1) (k := 0) (v := .nat n) rfl)).mono
      (by have : (n + 1) * ((2 ^ n).size + 2) ≤ (8 * 75) * (K * K) :=
            mul_sq_coef 8 75 K (by clear * - hK_pos hn_le; omega) (by clear * - hK_pos hsz_2n; omega)
          have h4K2 : 4 ≤ K * K := Nat.mul_le_mul hK_pos hK_pos
          simp only [Val.bitSize, hsz2]; clear * - this hsz_n hK12 h4K2 h12; omega)
      (by simp only [Val.bitSize, hsz2]; clear * - he1 hsz_2n hsz_n hK_pos; omega)
  have hB3 : Bounded (.sub (.var 0) (.constNat 1)) e2 (.nat st) (200 * K) (150 * K) :=
    (Bounded.sub (Bounded.var (env := e2) (k := 0) (v := .nat p) rfl) (Bounded.constNat 1 e2)).mono
      (by simp only [Val.bitSize, hsz1]; clear * - hsz_p hK_pos; omega)
      (by have hst_sz' : (p - 1).size ≤ 64 * K := hsz_st
          simp only [Val.bitSize, hsz1]; clear * - hst_sz' hsz_p he2 hK_pos; omega)
  have hB4 : Bounded (.appendRep (.var 4) (.sub (.var 0) (.bitsLen (.var 4))) (.constBool false))
      e3 (.bits u) (400 * K) (240 * K) := by
    have hlen := (Bounded.bitsLen (Bounded.var (env := e3) (k := 4) (v := .bits w) rfl)).mono
      (by simp only [Val.bitSize]; clear * - hsz_wl hK_pos; omega : _ ≤ 4 * K)
      (by simp only [Val.bitSize]; clear * - he3 hsz_wl hK_pos; omega : _ ≤ 150 * K)
    have hsub := (Bounded.sub (Bounded.var (env := e3) (k := 0) (v := .nat st) rfl) hlen).mono
      (by simp only [Val.bitSize]; clear * - hsz_st hsz_wl hK_pos; omega : _ ≤ 200 * K)
      (by simp only [Val.bitSize]; clear * - he3 hsz_st hsz_wl hsz_pad hK_pos; omega : _ ≤ 160 * K)
    exact (Bounded.appendRep (Bounded.var (env := e3) (k := 4) (v := .bits w) rfl) hsub
      (Bounded.constBool false e3)).mono (by simp only [Val.bitSize]; clear * - hp_le hsz_wl hK_pos; omega)
      (by simp only [Val.bitSize]; clear * - he3 hu_len hp_le hK_pos; omega)
  have hB5 : Bounded (.letIn (.var 3) gProg) e4 (.nat G) (tg n + 10 * K) (220 * K + sg n) :=
    (Bounded.letIn ((Bounded.var (env := e4) (k := 3) (v := .nat n) rfl).mono
      (by simp only [Val.bitSize]; clear * - hsz_n hK_pos; omega : _ ≤ 8 * K)
      (by simp only [Val.bitSize]; clear * - he4 hsz_n hK_pos; omega : _ ≤ 215 * K))
      (hgProg n e4)).mono (by clear * - hK_pos; omega) (by clear * - he4 hK_pos; omega)
  have hsz_8n : (8 * n).size ≤ 48 * K := Nat.le_trans (nat_size_le_self _) (by omega)
  have hsz_div : (p / (8 * n)).size ≤ 64 * K := Nat.le_trans (nat_div_size_le p _) hsz_p
  have hcond : Bounded (.leNat (.var 0) (.div (.var 3) (.mul (.constNat 8) (.var 4)))) e5
      (.bool (decide (G ≤ p / (8 * n)))) (20000 * (K * K) + 4 * G.size) (300 * K + G.size) := by
    have h8n : Bounded (.mul (.constNat 8) (.var 4)) e5 (.nat (8 * n)) (200 * (K * K)) (260 * K + G.size) :=
      (Bounded.mul (Bounded.constNat 8 e5) (Bounded.var (env := e5) (k := 4) (v := .nat n) rfl)).mono
        (by have : (4 + n.size + 2) ^ 2 ≤ 100 * (K * K) :=
              sq_coef_le 10 K (by clear * - hK_pos hsz_n; omega : _ ≤ 10 * K)
            simp only [Val.bitSize, hsz8]; clear * - this hsz_n hK12 h12; omega)
        (by simp only [Val.bitSize, hsz8]; clear * - hsz_n hsz_8n he5 hK_pos; omega)
    have hdiv : Bounded (.div (.var 3) (.mul (.constNat 8) (.var 4))) e5 (.nat (p / (8 * n)))
        (16000 * (K * K)) (280 * K + G.size) :=
      (Bounded.div (Bounded.var (env := e5) (k := 3) (v := .nat p) rfl) h8n).mono
        (by have : (p.size + (8 * n).size + 2) ^ 2 ≤ 14400 * (K * K) :=
              sq_coef_le 120 K (by clear * - hK_pos hsz_p hsz_8n; omega : _ ≤ 120 * K)
            simp only [Val.bitSize]; clear * - this hsz_p hK12 h12; omega)
        (by simp only [Val.bitSize]; clear * - hsz_p hsz_div he5 hK_pos; omega)
    exact (Bounded.leNat (Bounded.var (env := e5) (k := 0) (v := .nat G) rfl) hdiv).mono
      (by simp only [Val.bitSize]; clear * - hsz_div hK12 h12; omega)
      (by simp only [Val.bitSize]; clear * - he5 hK_pos; omega)
  have hite : Bounded (.ite (.leNat (.var 0) (.div (.var 3) (.mul (.constNat 8) (.var 4))))
      (.letIn (.add (.var 4) (.var 0)) (.letIn (circuitCountProg 1 0) (.loop (.var 5) (.var 3) sizeB2AvoidBody)))
      (.appendBit (.var 1) (.constBool false))) e5 (.bits (sizeB2Avoid gfn i w))
      (2 ^ 76 * ((Cact + 1) * K ^ 6) + G.size ^ 2) (2 ^ 22 * K + 2 * G.size) := by
    refine (Bounded.ite hcond (v := .bits (sizeB2Avoid gfn i w))
      (tt := 2 ^ 75 * ((Cact + 1) * K ^ 6)) (st := 2 ^ 22 * K - 10)
      (te := 400 * K) (se := 300 * K + G.size) (fun hG_b => ?_) (fun hG_b => ?_)).mono
      (ite_time_pow_le (e := 75)
        (le_two_pow_mul_of_ge16 (c := 21000) (by omega) (by decide) (by decide))
        (le_two_pow_mul_of_ge16 (c := 400) (by omega) (by decide) (by decide)))
      (ite_space_le (by omega) (by omega) (by omega))
    · have hG : G ≤ p / (8 * n) := by simpa using hG_b
      have hCact_eq : Cact = circuitCount n G := by simp [Cact, G, p, hG]
      have hres : sizeB2Avoid gfn i w = (List.range p).foldl (fun acc j =>
          let c0 := aliveB2 n G (j + 1) (acc ++ [false]); let c1 := aliveB2 n G (j + 1) (acc ++ [true])
          acc ++ [decide (c1 ≤ c0)]) u := by
        unfold sizeB2Avoid sliceStart; dsimp only; split_ifs with h
        · rfl
        · exact absurd hG h
      rw [hres, hCact_eq]
      exact sizeB2AvoidTrue_bounded n G p st K i u w hK_pos (by omega) hn_le rfl hp_le rfl hu_len hG he5
    · have hG : ¬ G ≤ p / (8 * n) := by intro h; simp [h] at hG_b
      have hres : sizeB2Avoid gfn i w = u ++ [false] := by
        unfold sizeB2Avoid sliceStart; dsimp only; split_ifs with h
        · exact absurd h hG
        · rfl
      rw [hres]; exact (Bounded.appendBit (Bounded.var (env := e5) (k := 1) (v := .bits u) rfl)
        (Bounded.constBool false e5)).mono (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  exact (Bounded.letIn hB1 (Bounded.letIn hB2 (Bounded.letIn hB3 (Bounded.letIn hB4 (Bounded.letIn hB5 hite))))).mono
    (by have hrem : 64 * K + 1024 * (K * K) + 200 * K + 400 * K + 10 * K + 5 ≤
            2 ^ 76 * ((Cact + 1) * K ^ 6) :=
          le_two_pow_mul_of_ge16 (c := 2000) (by clear * - hK_pos hK12 hK2_V; omega) (by decide) (by decide)
        have hsum := add_le_two_pow_succ_mul (e := 76) (le_refl (2 ^ 76 * ((Cact + 1) * K ^ 6))) hrem
        have hGeq : G.size ^ 2 = (gfn n).size ^ 2 := rfl
        generalize 2 ^ 76 * ((Cact + 1) * K ^ 6) = X at hsum ⊢
        generalize 2 ^ 77 * ((Cact + 1) * K ^ 6) = Y at hsum ⊢; omega)
    (by simp only [Nat.add_assoc, max_add_le_iff]; clear * - hK_pos; repeat' apply And.intro <;> omega)

/-- Outer loop body for `sizeB2MartProg gProg` inside `env = [n, sumAcc, M, L, w]`. -/
private def sizeB2MartOuterBody (gProg : ResExpr) : ResExpr :=
  .letIn (.pow (.constNat 2) (.var 0))
    (.letIn (.ite (.ltNat (.var 1) (.constNat 6)) (.constNat 0)
        (.sub (.var 0) (.pow (.constNat 2) (.sub (.var 1) (.constNat 2)))))
      (.letIn
        (.ite (.ltNat (.var 2) (.constNat 6)) (.constNat 1)
          (.letIn (.letIn (.var 2) gProg)
            (.ite (.leNat (.var 0) (.div (.var 2) (.mul (.constNat 8) (.var 3))))
              (.letIn (.add (.var 3) (.var 0))
                (.letIn (circuitCountProg 1 0)
                  (.letIn (.sub (.var 4) (.constNat 1))
                    (.letIn (.sub (.bitsLen (.var 10)) (.var 0))
                      (.letIn (.ite (.ltNat (.var 0) (.var 6)) (.var 0) (.var 6))
                        (.add (.sub (.pow (.constNat 2) (.var 6)) (.var 3))
                          (.mul (aliveB2Prog 3 0 2 5 4 12) (.pow (.constNat 2) (.var 0)))))))))
              (.pow (.constNat 2) (.var 1)))))
        (.add (.var 4) (.mul (.var 0) (.pow (.constNat 2)
          (.add (.sub (.var 6) (.var 3)) (.sub (.var 5) (.var 1))))))))

/-- `ResExpr` realizing the `logSumRat (sizeB2Comp gfn) sizeB2Exp` martingale given `gProg`. -/
private def sizeB2MartProg (gProg : ResExpr) : ResExpr :=
  .letIn (.log2 (.add (.bitsLen (.var 0)) (.constNat 1)))
    (.letIn (.pow (.constNat 2) (.var 0))
      (.ratDivNat
        (.loop (.add (.var 1) (.constNat 1)) (.pow (.constNat 2) (.var 0)) (sizeB2MartOuterBody gProg))
        (.pow (.constNat 2) (.add (.add (.var 1) (.constNat 1)) (.var 0)))))

/-- Helper: `Bounded` specification for the true branch of `sizeB2MartComp_bounded`. -/
private theorem sizeB2MartCompTrue_bounded (n G sumAcc M L K : Nat) (w : Prefix)
    (hK_pos : 1 ≤ K) (hn6 : 6 ≤ n) (hp_le : 2 ^ n ≤ K)
    (hG : G ≤ 2 ^ n / (8 * n)) (hw_len : w.length + 1 = K)
    (henvG' : Val.envBitSize
      [Val.nat G, Val.nat (sizeB2Exp n), Val.nat (2 ^ n), Val.nat n,
       Val.nat sumAcc, Val.nat M, Val.nat L, Val.bits w] ≤ 26 * K) :
    let p := 2 ^ n; let E := sizeB2Exp n
    let envG : List Val :=
      [Val.nat G, Val.nat E, Val.nat p, Val.nat n, Val.nat sumAcc, Val.nat M, Val.nat L, Val.bits w]
    let C := circuitCount n G; let r := min (w.length - (p - 1)) p
    Bounded
      (.letIn (.add (.var 3) (.var 0))
        (.letIn (circuitCountProg 1 0)
          (.letIn (.sub (.var 4) (.constNat 1))
            (.letIn (.sub (.bitsLen (.var 10)) (.var 0))
              (.letIn (.ite (.ltNat (.var 0) (.var 6)) (.var 0) (.var 6))
                (.add (.sub (.pow (.constNat 2) (.var 6)) (.var 3))
                  (.mul (aliveB2Prog 3 0 2 5 4 12) (.pow (.constNat 2) (.var 0)))))))))
      envG (.nat (2 ^ E - C + aliveB2 n G r w * 2 ^ r))
      (2 ^ 50 * ((C + 1) * K ^ 4)) (2 ^ 17 * K - 10) := by
  intro p E envG C r; have henvG : Val.envBitSize envG ≤ 26 * K := henvG'
  have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K hK_pos; have h12 : 1 ≤ K * K := Nat.mul_pos hK_pos hK_pos
  have hK24 : K * K ≤ K ^ 4 := pow2_le_pow4 hK_pos
  have hK2_C : K * K ≤ (C + 1) * K ^ 4 := Nat.le_trans hK24 (Nat.le_mul_of_pos_left _ (by omega))
  have hsz_wl : w.length.size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
  have hn_le : n ≤ K := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hp_le; have hE_le : E ≤ p := sizeB2Exp_le n
  have hG_le_p : G ≤ p := Nat.le_trans hG (Nat.div_le_self _ _); have hsz1 := nat_size_1
  have hsz2 := nat_size_2; have hsz_n : n.size ≤ K := Nat.le_trans (nat_size_le_self n) hn_le
  have hsz_p : p.size ≤ K := Nat.le_trans (nat_size_le_self p) hp_le
  have hsz_E : E.size ≤ K := Nat.le_trans (nat_size_le_self E) (by omega)
  have hG_sz : G.size ≤ K := Nat.le_trans (nat_size_le_self G) (by omega)
  have hsz_2E : (2 ^ E).size ≤ K + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega)); set W := n + G
  have hW_le : W ≤ 2 * K := (by omega); have hW_sz : W.size ≤ 2 * K := Nat.le_trans (nat_size_le_self W) hW_le
  have hsz_nG : (n + G).size ≤ 2 * K := hW_sz
  have hC_le_2E : C ≤ 2 ^ E := by
    dsimp only [E, sizeB2Exp, C]; simp only [show ¬ n < 6 by omega, ↓reduceIte]
    exact circuitCount_le_two_pow_sub_quarter hn6 hG
  have hC_le_2K : C ≤ 2 ^ K := Nat.le_trans hC_le_2E (Nat.pow_le_pow_right (by decide) (by omega))
  have hC_sz : C.size ≤ K + 1 := nat_size_of_le_pow hC_le_2K
  set st := p - 1; set rem := w.length - st; have hst_sz : st.size ≤ K := Nat.le_trans (nat_size_le_self st) (by omega)
  have hrem_sz : rem.size ≤ K := Nat.le_trans (nat_size_le_self rem) (by omega)
  have hr_le : r ≤ p := Nat.min_le_right _ _; have hr_sz : r.size ≤ K := Nat.le_trans (nat_size_le_self r) (by omega)
  let eWt := Val.nat W :: envG; let eC := Val.nat C :: eWt; let eSt := Val.nat st :: eC; let eRem := Val.nat rem :: eSt
  let eR := Val.nat r :: eRem
  have heWt : Val.envBitSize eWt ≤ 30 * K := by simp only [eWt, Val.envBitSize, Val.bitSize]; omega
  have heC : Val.envBitSize eC ≤ 33 * K := by simp only [eC, Val.envBitSize, Val.bitSize]; omega
  have heSt : Val.envBitSize eSt ≤ 36 * K := by simp only [eSt, Val.envBitSize, Val.bitSize]; omega
  have heRem : Val.envBitSize eRem ≤ 39 * K := by simp only [eRem, Val.envBitSize, Val.bitSize]; omega
  have heR : Val.envBitSize eR ≤ 42 * K := by simp only [eR, Val.envBitSize, Val.bitSize]; omega
  have hBW : Bounded (.add (.var 3) (.var 0)) envG (.nat W) (16 * K) (36 * K) :=
    (Bounded.add (Bounded.var (env := envG) (k := 3) (v := .nat n) rfl)
      (Bounded.var (env := envG) (k := 0) (v := .nat G) rfl)).mono
      (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hBC : Bounded (circuitCountProg 1 0) eWt (.nat C) (128 * ((12 * K) * (12 * K))) (20 * (12 * K)) :=
    circuitCountProg_bounded 1 0 n G eWt (12 * K) (by omega) rfl rfl (by omega) (by omega)
      (Nat.le_trans hC_le_2K (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
  have hBst : Bounded (.sub (.var 4) (.constNat 1)) eC (.nat st) (10 * K) (40 * K) :=
    (Bounded.sub (Bounded.var (env := eC) (k := 4) (v := .nat p) rfl) (Bounded.constNat 1 eC)).mono
      (by simp only [Val.bitSize, hsz1]; omega)
      (by have : (p - 1).size ≤ K := hst_sz; simp only [Val.bitSize, hsz1]; omega)
  have hBrem : Bounded (.sub (.bitsLen (.var 10)) (.var 0)) eSt (.nat rem) (20 * K) (46 * K) := by
    have hlen := (Bounded.bitsLen (Bounded.var (env := eSt) (k := 10) (v := .bits w) rfl)).mono
      (by simp only [Val.bitSize]; omega : _ ≤ 4 * K) (by simp only [Val.bitSize]; omega : _ ≤ 40 * K)
    exact (Bounded.sub hlen (Bounded.var (env := eSt) (k := 0) (v := .nat st) rfl)).mono
      (by have : w.length.size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
          simp only [Val.bitSize]; omega)
      (by have : w.length.size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
          have : (w.length - st).size ≤ K := hrem_sz; simp only [Val.bitSize]; omega)
  have hBr : Bounded (.ite (.ltNat (.var 0) (.var 6)) (.var 0) (.var 6)) eRem (.nat r) (20 * K) (50 * K) := by
    have hlt := (Bounded.ltNat (Bounded.var (env := eRem) (k := 0) (v := .nat rem) rfl)
      (Bounded.var (env := eRem) (k := 6) (v := .nat p) rfl)).mono
      (by simp only [Val.bitSize]; omega : _ ≤ 12 * K) (by simp only [Val.bitSize]; omega : _ ≤ 44 * K)
    refine (Bounded.ite hlt (v := .nat r) (tt := 4 * K) (st := 46 * K) (te := 4 * K) (se := 46 * K)
      (fun hr1 => ?_) (fun hr1 => ?_)).mono (by omega) (by omega)
    · have : rem < p := by simpa using hr1
      rw [show r = rem by dsimp only [r]; omega]
      exact (Bounded.var (env := eRem) (k := 0) (v := .nat rem) rfl).mono
        (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
    · have : ¬ rem < p := by intro h; simp [h] at hr1
      rw [show r = p by dsimp only [r]; omega]
      exact (Bounded.var (env := eRem) (k := 6) (v := .nat p) rfl).mono
        (by simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
  have hBalive : Bounded (aliveB2Prog 3 0 2 5 4 12) eR (.nat (aliveB2 n G r w))
      (2 ^ 29 * (C + 1) * (24 * K) ^ 4) (2048 * (24 * K)) :=
    aliveB2Prog_bounded 3 0 2 5 4 12 n G r w eR (24 * K) (by omega)
      rfl rfl rfl rfl rfl rfl (Nat.le_trans hC_le_2K (Nat.pow_le_pow_right (by decide) (by omega)))
      hr_le (by omega) (by dsimp only [sliceStart]; omega) (by omega) (by omega)
  have hsz_2r : (2 ^ r).size ≤ K + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  have hsz_al : (aliveB2 n G r w).size ≤ K + 1 := Nat.le_trans (Nat.size_le_size (aliveB2_le_count _ _ _ _)) hC_sz
  have hsz_sub : (2 ^ E - C).size ≤ K + 1 := Nat.le_trans (Nat.size_le_size (Nat.sub_le _ _)) hsz_2E
  have hmul_le : aliveB2 n G r w * 2 ^ r ≤ 2 ^ (2 * K) := by
    have ha : aliveB2 n G r w ≤ 2 ^ K := Nat.le_trans (aliveB2_le_count _ _ _ _) hC_le_2K
    calc _ ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 ^ (2 * K) := by rw [← Nat.pow_add]; congr 1; omega
  have hsz_mul : (aliveB2 n G r w * 2 ^ r).size ≤ 2 * K + 1 := nat_size_of_le_pow hmul_le
  have hsz_tot : (2 ^ E - C + aliveB2 n G r w * 2 ^ r).size ≤ 2 * K + 2 := by
    have htot : 2 ^ E - C + aliveB2 n G r w * 2 ^ r < 2 ^ (2 * K + 2) := by
      have h1 : 2 ^ E - C ≤ 2 ^ (2 * K) := Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2p : 1 ≤ 2 ^ (2 * K) := Nat.one_le_two_pow; rw [Nat.pow_succ, Nat.pow_succ]; omega
    exact Nat.size_le.mpr htot
  have hB2E : Bounded (.pow (.constNat 2) (.var 6)) eR (.nat (2 ^ E)) (16 * (K * K)) (50 * K) :=
    (Bounded.pow (Bounded.constNat 2 eR) (Bounded.var (env := eR) (k := 6) (v := .nat E) rfl)).mono
      (by have : (E + 1) * ((2 ^ E).size + 2) ≤ (2 * 4) * (K * K) :=
            mul_sq_coef 2 4 K (by clear * - hK_pos hE_le hp_le; omega) (by clear * - hK_pos hsz_2E; omega)
          simp only [Val.bitSize, hsz2]; clear * - this hsz_E hK12 h12; omega)
      (by simp only [Val.bitSize, hsz2]; clear * - heR hsz_E hsz_2E hK_pos; omega)
  have hBsub : Bounded (.sub (.pow (.constNat 2) (.var 6)) (.var 3)) eR (.nat (2 ^ E - C))
      (28 * (K * K)) (54 * K) :=
    (Bounded.sub hB2E (Bounded.var (env := eR) (k := 3) (v := .nat C) rfl)).mono
      (by simp only [Val.bitSize]; clear * - hsz_2E hC_sz hK_pos hK12 h12; omega)
      (by simp only [Val.bitSize]; clear * - heR hsz_2E hC_sz hsz_sub hK_pos; omega)
  have hB2r : Bounded (.pow (.constNat 2) (.var 0)) eR (.nat (2 ^ r)) (16 * (K * K)) (50 * K) :=
    (Bounded.pow (Bounded.constNat 2 eR) (Bounded.var (env := eR) (k := 0) (v := .nat r) rfl)).mono
      (by have : (r + 1) * ((2 ^ r).size + 2) ≤ (2 * 4) * (K * K) :=
            mul_sq_coef 2 4 K (by clear * - hK_pos hr_le hp_le; omega) (by clear * - hK_pos hsz_2r; omega)
          simp only [Val.bitSize, hsz2]; clear * - this hr_sz hK12 h12; omega)
      (by simp only [Val.bitSize, hsz2]; clear * - heR hr_sz hsz_2r hK_pos; omega)
  have h24 : 2 ^ 29 * (C + 1) * (24 * K) ^ 4 ≤ 2 ^ 48 * ((C + 1) * K ^ 4) := by
    have hpow : (24 : Nat) ^ 4 ≤ 2 ^ 19 := by decide
    calc 2 ^ 29 * (C + 1) * (24 * K) ^ 4
        = 2 ^ 29 * 24 ^ 4 * ((C + 1) * K ^ 4) := by
          rw [Nat.mul_pow, Nat.mul_assoc (2 ^ 29), Nat.mul_left_comm (C + 1) (24 ^ 4), ← Nat.mul_assoc (2 ^ 29)]
      _ ≤ 2 ^ 29 * 2 ^ 19 * ((C + 1) * K ^ 4) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = 2 ^ 48 * ((C + 1) * K ^ 4) := by rw [← Nat.pow_add]
  have hBmul : Bounded (.mul (aliveB2Prog 3 0 2 5 4 12) (.pow (.constNat 2) (.var 0))) eR
      (.nat (aliveB2 n G r w * 2 ^ r)) (2 ^ 49 * ((C + 1) * K ^ 4)) (60000 * K) :=
    (Bounded.mul hBalive hB2r).mono
      (by have hsq : ((aliveB2 n G r w).size + (2 ^ r).size + 2) ^ 2 ≤ 36 * (K * K) :=
            sq_coef_le 6 K (by clear * - hK_pos hsz_al hsz_2r; omega : _ ≤ 6 * K)
          have hrem_b : 16 * (K * K) + (((aliveB2 n G r w).size + (2 ^ r).size + 2) ^ 2 + 1) ≤
              2 ^ 48 * ((C + 1) * K ^ 4) :=
            le_two_pow_mul_of_ge16 (c := 100) (by clear * - hsq hK2_C h12; omega) (by decide) (by decide)
          have hsum := add_le_two_pow_succ_mul (e := 48) h24 hrem_b; generalize 2 ^ 49 * ((C + 1) * K ^ 4) = Y at hsum ⊢
          clear * - hsum; omega) (by clear * - hK_pos hsz_mul heR; omega)
  have hBadd : Bounded (.add (.sub (.pow (.constNat 2) (.var 6)) (.var 3))
      (.mul (aliveB2Prog 3 0 2 5 4 12) (.pow (.constNat 2) (.var 0)))) eR
      (.nat (2 ^ E - C + aliveB2 n G r w * 2 ^ r))
      (2 ^ 49 * ((C + 1) * K ^ 4) + 100 * (K * K)) (65000 * K) :=
    (Bounded.add hBsub hBmul).mono
      (by generalize 2 ^ 49 * ((C + 1) * K ^ 4) = X; clear * - hsz_sub hsz_mul hsz_tot hK_pos hK12 h12; omega)
      (by clear * - hK_pos hsz_tot heR; omega)
  have h12_eq : 128 * ((12 * K) * (12 * K)) = 18432 * (K * K) := by
    calc 128 * ((12 * K) * (12 * K)) = (128 * (12 * 12)) * (K * K) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = 18432 * (K * K) := by rw [show (128 : Nat) * (12 * 12) = 18432 by decide]
  exact (Bounded.letIn hBW (Bounded.letIn hBC (Bounded.letIn hBst
    (Bounded.letIn hBrem (Bounded.letIn hBr hBadd))))).mono
    (by rw [h12_eq]
        have hrem_b : 16 * K + 18432 * (K * K) + 10 * K + 20 * K + 20 * K + 100 * (K * K) + 5 ≤
            2 ^ 49 * ((C + 1) * K ^ 4) :=
          le_two_pow_mul_of_ge16 (c := 20000) (by clear * - hK_pos hK12 h12 hK2_C; omega) (by decide) (by decide)
        have hsum := add_le_two_pow_succ_mul (e := 49) (le_refl (2 ^ 49 * ((C + 1) * K ^ 4))) hrem_b
        generalize 2 ^ 49 * ((C + 1) * K ^ 4) = X at hsum ⊢
        generalize 2 ^ 50 * ((C + 1) * K ^ 4) = Y at hsum ⊢; clear * - hsum; omega)
    (by simp only [Nat.add_assoc, max_add_le_iff]; clear * - hK_pos; repeat' apply And.intro <;> omega)

/-- Helper: `Bounded` specification for the inner component expression of `sizeB2MartOuterBody`. -/
private theorem sizeB2MartComp_bounded (gfn : Nat → Nat) (gProg : ResExpr) (tg sg : Nat → Nat)
    (hgProg : ∀ (n : Nat) (rest : List Val),
      Bounded gProg (Val.nat n :: rest) (.nat (gfn n)) (tg n) (Val.envBitSize rest + sg n))
    (w : Prefix) (n sumAcc : Nat)
    (hn : n ≤ Nat.log 2 (w.length + 1)) (hsum_le : sumAcc ≤ 2 ^ (5 * (w.length + 1) + 2)) :
    let K := w.length + 1; let L := Nat.log 2 (w.length + 1); let M := 2 ^ L; let p := 2 ^ n
    let E := sizeB2Exp n; let Cact := if 6 ≤ n ∧ gfn n ≤ 2 ^ n / (8 * n) then circuitCount n (gfn n) else 0
    let envE : List Val := [Val.nat E, Val.nat p, Val.nat n, Val.nat sumAcc, Val.nat M, Val.nat L, Val.bits w]
    Bounded
      (.ite (.ltNat (.var 2) (.constNat 6)) (.constNat 1)
        (.letIn (.letIn (.var 2) gProg)
          (.ite (.leNat (.var 0) (.div (.var 2) (.mul (.constNat 8) (.var 3))))
            (.letIn (.add (.var 3) (.var 0))
              (.letIn (circuitCountProg 1 0)
                (.letIn (.sub (.var 4) (.constNat 1))
                  (.letIn (.sub (.bitsLen (.var 10)) (.var 0))
                    (.letIn (.ite (.ltNat (.var 0) (.var 6)) (.var 0) (.var 6))
                      (.add (.sub (.pow (.constNat 2) (.var 6)) (.var 3))
                        (.mul (aliveB2Prog 3 0 2 5 4 12) (.pow (.constNat 2) (.var 0)))))))))
            (.pow (.constNat 2) (.var 1)))))
      envE (.nat (sizeB2Comp gfn n w))
      (2 ^ 53 * ((Cact + 1) * K ^ 4) + tg n + (gfn n).size ^ 2)
      (2 ^ 18 * K + sg n + 2 * (gfn n).size) := by
  intro K L M p E Cact envE; have hK_pos : 1 ≤ K := Nat.succ_pos w.length
  have hK_pow : ∀ a b, a ≤ b → K ^ a ≤ K ^ b := fun a b hab => Nat.pow_le_pow_right hK_pos hab
  have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K hK_pos
  have hK14 : K ≤ K ^ 4 := by simpa using hK_pow 1 4 (by decide)
  have hK24 : K * K ≤ K ^ 4 := by rw [← Nat.pow_two]; exact hK_pow 2 4 (by decide)
  have h12 : 1 ≤ K * K := Nat.mul_pos hK_pos hK_pos; have h14 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK_pos
  have hK2_U : K * K ≤ (Cact + 1) * K ^ 4 := Nat.le_trans hK24 (Nat.le_mul_of_pos_left _ (by omega))
  have h1_U : 1 ≤ (Cact + 1) * K ^ 4 := Nat.le_trans h14 (Nat.le_mul_of_pos_left _ (by omega))
  have hM_le : M ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hL_le : L ≤ K := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hM_le
  have hp_le : p ≤ M := Nat.pow_le_pow_right (by decide) hn; have hE_le : E ≤ p := sizeB2Exp_le n
  have hsz1 : (1 : Nat).size = 1 := (by decide); have hsz2 : (2 : Nat).size = 2 := (by decide)
  have hsz6 : (6 : Nat).size = 3 := (by decide); have hsz8 : (8 : Nat).size = 4 := (by decide)
  have hsz_n : n.size ≤ K := Nat.le_trans (nat_size_le_self n) (by omega)
  have hsz_L : L.size ≤ K := Nat.le_trans (nat_size_le_self L) hL_le
  have hsz_M : M.size ≤ K := Nat.le_trans (nat_size_le_self M) hM_le
  have hsz_p : p.size ≤ K := Nat.le_trans (nat_size_le_self p) (by omega)
  have hsz_E : E.size ≤ K := Nat.le_trans (nat_size_le_self E) (by omega)
  have hsz_sum : sumAcc.size ≤ 5 * K + 3 := nat_size_of_le_pow hsum_le
  have henvE : Val.envBitSize envE ≤ 12 * K + 10 := by
    simp only [envE, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
  have hlt6 : Bounded (.ltNat (.var 2) (.constNat 6)) envE (.bool (decide (n < 6))) (16 * K) (26 * K) :=
    (Bounded.ltNat (Bounded.var (env := envE) (k := 2) (v := .nat n) rfl) (Bounded.constNat 6 envE)).mono
      (by simp only [Val.bitSize, hsz6]; omega) (by simp only [Val.bitSize, hsz6]; omega)
  refine (Bounded.ite hlt6 (v := .nat (sizeB2Comp gfn n w))
    (tt := 4) (st := 26 * K) (te := 2 ^ 52 * ((Cact + 1) * K ^ 4) + (tg n + (gfn n).size ^ 2))
    (se := 2 ^ 18 * K - 10 + sg n + 2 * (gfn n).size) (fun h6 => ?_) (fun h6 => ?_)).mono
    (by rw [Nat.add_assoc (2 ^ 53 * ((Cact + 1) * K ^ 4))]
        exact ite_time_pow_le_right (a := 16 * K) (b := 4) (e := 52)
          (U := (Cact + 1) * K ^ 4) (X := tg n + (gfn n).size ^ 2)
          (le_two_pow_mul_of_ge16 (c := 20) (by omega) (by decide) (by decide))
          (le_two_pow_mul_of_ge16 (c := 4) (by omega) (by decide) (by decide)))
    (ite_space_le (by omega) (by omega) (by omega))
  · have hn6 : n < 6 := by simpa using h6
    simp only [sizeB2Comp, hn6, ↓reduceIte]
    exact (Bounded.constNat 1 envE).mono (by simp only [hsz1]; omega) (by simp only [hsz1]; omega)
  · have hn6 : ¬ n < 6 := by intro h; simp [h] at h6
    set G := gfn n
    have hBG : Bounded (.letIn (.var 2) gProg) envE (.nat G) (tg n + 4 * K) (30 * K + sg n) :=
      (Bounded.letIn ((Bounded.var (env := envE) (k := 2) (v := .nat n) rfl).mono
        (by simp only [Val.bitSize]; omega : _ ≤ 2 * K) (by simp only [Val.bitSize]; omega : _ ≤ 26 * K))
        (hgProg n envE)).mono (by omega) (by omega)
    let envG := Val.nat G :: envE
    have henvG : Val.envBitSize envG ≤ 13 * K + 11 + G.size := by simp only [envG, Val.envBitSize, Val.bitSize]; omega
    have hsz_8n : (8 * n).size ≤ 8 * K := Nat.le_trans (nat_size_le_self _) (by omega)
    have hsz_div : (p / (8 * n)).size ≤ K := Nat.le_trans (nat_div_size_le p _) hsz_p
    have hcond : Bounded (.leNat (.var 0) (.div (.var 2) (.mul (.constNat 8) (.var 3)))) envG
        (.bool (decide (G ≤ p / (8 * n)))) (400 * (K * K) + 4 * G.size) (40 * K + G.size) := by
      have h8n : Bounded (.mul (.constNat 8) (.var 3)) envG (.nat (8 * n)) (100 * (K * K)) (36 * K + G.size) :=
        (Bounded.mul (Bounded.constNat 8 envG) (Bounded.var (env := envG) (k := 3) (v := .nat n) rfl)).mono
          (by have : (4 + n.size + 2) ^ 2 ≤ 49 * (K * K) :=
                sq_coef_le 7 K (by clear * - hK_pos hsz_n; omega : _ ≤ 7 * K)
              simp only [Val.bitSize, hsz8]; clear * - this hsz_n hK12 h12; omega)
          (by simp only [Val.bitSize, hsz8]; clear * - hsz_n hsz_8n henvG hK_pos; omega)
      have hdiv : Bounded (.div (.var 2) (.mul (.constNat 8) (.var 3))) envG (.nat (p / (8 * n)))
          (300 * (K * K)) (38 * K + G.size) :=
        (Bounded.div (Bounded.var (env := envG) (k := 2) (v := .nat p) rfl) h8n).mono
          (by have : (p.size + (8 * n).size + 2) ^ 2 ≤ 121 * (K * K) :=
                sq_coef_le 11 K (by clear * - hK_pos hsz_p hsz_8n; omega : _ ≤ 11 * K)
              simp only [Val.bitSize]; clear * - this hsz_p hK12 h12; omega)
          (by simp only [Val.bitSize]; clear * - hsz_p hsz_div henvG hK_pos; omega)
      exact (Bounded.leNat (Bounded.var (env := envG) (k := 0) (v := .nat G) rfl) hdiv).mono
        (by simp only [Val.bitSize]; clear * - hsz_div hK12 h12; omega)
        (by simp only [Val.bitSize]; clear * - henvG hK_pos; omega)
    have hsz_2E : (2 ^ E).size ≤ K + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
    have hite : Bounded (.ite (.leNat (.var 0) (.div (.var 2) (.mul (.constNat 8) (.var 3))))
        (.letIn (.add (.var 3) (.var 0))
          (.letIn (circuitCountProg 1 0)
            (.letIn (.sub (.var 4) (.constNat 1))
              (.letIn (.sub (.bitsLen (.var 10)) (.var 0))
                (.letIn (.ite (.ltNat (.var 0) (.var 6)) (.var 0) (.var 6))
                  (.add (.sub (.pow (.constNat 2) (.var 6)) (.var 3))
                    (.mul (aliveB2Prog 3 0 2 5 4 12) (.pow (.constNat 2) (.var 0)))))))))
        (.pow (.constNat 2) (.var 1))) envG (.nat (sizeB2Comp gfn n w))
        (2 ^ 51 * ((Cact + 1) * K ^ 4) + G.size ^ 2) (2 ^ 17 * K + 2 * G.size) := by
      refine (Bounded.ite hcond (v := .nat (sizeB2Comp gfn n w))
        (tt := 2 ^ 50 * ((Cact + 1) * K ^ 4)) (st := 2 ^ 17 * K - 10)
        (te := 40 * (K * K)) (se := 40 * K + G.size) (fun hG_b => ?_) (fun hG_b => ?_)).mono
        (ite_time_pow_le (e := 50)
          (le_two_pow_mul_of_ge16 (c := 500) (by omega) (by decide) (by decide))
          (le_two_pow_mul_of_ge16 (c := 40) (by omega) (by decide) (by decide)))
        (ite_space_le (by omega) (by omega) (by omega))
      · have hG : G ≤ p / (8 * n) := by simpa using hG_b
        have hCact_eq : Cact = circuitCount n G := by simp [Cact, G, p, hG, show 6 ≤ n by omega]
        have hG_sz : G.size ≤ K :=
          Nat.le_trans (nat_size_le_self G) (Nat.le_trans hG (Nat.le_trans (Nat.div_le_self _ _) (by omega)))
        have henvG' : Val.envBitSize envG ≤ 26 * K := (by omega)
        have hcomp_eq : sizeB2Comp gfn n w =
            2 ^ E - circuitCount n G + aliveB2 n G (min (w.length - (p - 1)) p) w * 2 ^ min (w.length - (p - 1)) p := by
          dsimp only [sizeB2Comp, sliceStart, G, p, E]
          simp only [hn6, show gfn n ≤ 2 ^ n / (8 * n) from hG, ↓reduceIte]
        rw [hcomp_eq, hCact_eq]
        exact sizeB2MartCompTrue_bounded n G sumAcc M L K w hK_pos (by omega) (by omega) hG rfl henvG'
      · have hG : ¬ gfn n ≤ 2 ^ n / (8 * n) := by intro h; simp [G, p, h] at hG_b
        have hcomp_eq : sizeB2Comp gfn n w = 2 ^ E := by dsimp only [sizeB2Comp]; simp only [hn6, hG, ↓reduceIte]; rfl
        rw [hcomp_eq]
        exact (Bounded.pow (Bounded.constNat 2 envG) (Bounded.var (env := envG) (k := 1) (v := .nat E) rfl)).mono
          (by have : (E + 1) * ((2 ^ E).size + 2) ≤ (2 * 4) * (K * K) :=
                mul_sq_coef 2 4 K (by clear * - hK_pos hE_le hp_le hM_le; omega) (by clear * - hK_pos hsz_2E; omega)
              simp only [Val.bitSize, hsz2]; clear * - this hsz_E hK12 h12; omega)
          (by simp only [Val.bitSize, hsz2]; clear * - hsz_E henvG hsz_2E hK_pos; omega)
    exact (Bounded.letIn hBG hite).mono
      (by have hrem : 4 * K + 1 ≤ 2 ^ 51 * ((Cact + 1) * K ^ 4) :=
            le_two_pow_mul_of_ge16 (c := 8) (by omega) (by decide) (by decide)
          have hsum := add_le_two_pow_succ_mul (e := 51) (le_refl (2 ^ 51 * ((Cact + 1) * K ^ 4))) hrem
          have hGeq : G.size ^ 2 = (gfn n).size ^ 2 := rfl; generalize 2 ^ 51 * ((Cact + 1) * K ^ 4) = X at hsum ⊢
          generalize 2 ^ 52 * ((Cact + 1) * K ^ 4) = Y at hsum ⊢; omega) (by omega)

/-- Helper: upper bound on the accumulated martingale numerator `num ≤ 2 ^ (5 * (|w| + 1) + 3)`. -/
private theorem sizeB2Mart_num_le (gfn : Nat → Nat) (w : Prefix) :
    let K := w.length + 1; let L := Nat.log 2 (w.length + 1); let M := 2 ^ L
    (List.range (L + 1)).foldl
      (fun a n => a + sizeB2Comp gfn n w * 2 ^ ((L - n) + (M - sizeB2Exp n))) (2 ^ M) ≤
      2 ^ (5 * K + 3) := by
  intro K L M; have hM_le : M ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hL_le : L ≤ w.length := Nat.le_of_lt_succ (by have : L < 2 ^ L := Nat.lt_two_pow_self; omega)
  have hfold : ∀ rem k a, k + rem = L + 1 → a ≤ (k + 1) * 2 ^ (4 * K + 2) →
      (List.range rem).foldl (fun acc r =>
        acc + sizeB2Comp gfn (k + r) w * 2 ^ ((L - (k + r)) + (M - sizeB2Exp (k + r)))) a ≤
        (L + 2) * 2 ^ (4 * K + 2) := by
    intro rem; induction rem with
    | zero => intro k a hsum ha; exact Nat.le_trans ha (Nat.mul_le_mul_right _ (by omega))
    | succ r ih =>
      intro k a hsum ha; rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]; simp only [Nat.add_zero]
      have hcomp_le : sizeB2Comp gfn k w ≤ 2 ^ (2 * K + 1) := by
        have : 2 ^ k ≤ M := Nat.pow_le_pow_right (by decide) (by omega : k ≤ L)
        exact Nat.le_trans (sizeB2Comp_le_pow gfn k w) (Nat.pow_le_pow_right (by decide) (by omega))
      have hwt_le : 2 ^ ((L - k) + (M - sizeB2Exp k)) ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by decide) (by omega)
      have hterm : sizeB2Comp gfn k w * 2 ^ ((L - k) + (M - sizeB2Exp k)) ≤ 2 ^ (4 * K + 2) := by
        calc _ ≤ 2 ^ (2 * K + 1) * 2 ^ (2 * K) := Nat.mul_le_mul hcomp_le hwt_le
          _ = 2 ^ (4 * K + 1) := by rw [← Nat.pow_add]; congr 1; omega
          _ ≤ 2 ^ (4 * K + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hcongr : (List.range r).foldl (fun acc x =>
          acc + sizeB2Comp gfn (k + (x + 1)) w * 2 ^ ((L - (k + (x + 1))) + (M - sizeB2Exp (k + (x + 1)))))
          (a + sizeB2Comp gfn k w * 2 ^ ((L - k) + (M - sizeB2Exp k))) =
          (List.range r).foldl (fun acc x =>
          acc + sizeB2Comp gfn (k + 1 + x) w * 2 ^ ((L - (k + 1 + x)) + (M - sizeB2Exp (k + 1 + x))))
          (a + sizeB2Comp gfn k w * 2 ^ ((L - k) + (M - sizeB2Exp k))) := by
        congr 1; funext acc x; rw [show k + (x + 1) = k + 1 + x by omega]
      rw [hcongr]; exact ih (k + 1) _ (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have h1 := hfold (L + 1) 0 (2 ^ M) (by omega)
    (by simp only [Nat.zero_add, Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hL2 : L + 2 ≤ 2 ^ (K + 1) := Nat.le_trans (by omega : L + 2 ≤ K + 1) (Nat.le_of_lt Nat.lt_two_pow_self)
  calc _ ≤ (L + 2) * 2 ^ (4 * K + 2) := by simpa using h1
    _ ≤ 2 ^ (K + 1) * 2 ^ (4 * K + 2) := Nat.mul_le_mul_right _ hL2
    _ = 2 ^ (5 * K + 3) := by rw [← Nat.pow_add]; congr 1; omega

/-- Helper: one outer loop step of `sizeB2MartProg gProg` is `Bounded`. -/
private theorem sizeB2MartOuterStep_bounded (gfn : Nat → Nat) (gProg : ResExpr) (tg sg : Nat → Nat)
    (hgProg : ∀ (n : Nat) (rest : List Val),
      Bounded gProg (Val.nat n :: rest) (.nat (gfn n)) (tg n) (Val.envBitSize rest + sg n))
    (w : Prefix) (Cmax tgMax sgMax gszMax n sumAcc : Nat)
    (hCmax : ∀ n ≤ Nat.log 2 (w.length + 1), 6 ≤ n → gfn n ≤ 2 ^ n / (8 * n) → circuitCount n (gfn n) ≤ Cmax)
    (htgMax : ∀ n ≤ Nat.log 2 (w.length + 1), tg n ≤ tgMax)
    (hsgMax : ∀ n ≤ Nat.log 2 (w.length + 1), sg n ≤ sgMax)
    (hgszMax : ∀ n ≤ Nat.log 2 (w.length + 1), (gfn n).size ≤ gszMax)
    (hn : n < Nat.log 2 (w.length + 1) + 1)
    (hinv : sumAcc ≤ (n + 1) * 2 ^ (4 * (w.length + 1) + 2)) :
    let K := w.length + 1; let L := Nat.log 2 (w.length + 1)
    let M := 2 ^ L; let next := sumAcc + sizeB2Comp gfn n w * 2 ^ ((L - n) + (M - sizeB2Exp n))
    next ≤ (n + 1 + 1) * 2 ^ (4 * K + 2) ∧
    Bounded (sizeB2MartOuterBody gProg)
      [Val.nat n, Val.nat sumAcc, Val.nat M, Val.nat L, Val.bits w] (.nat next)
      (2 ^ 54 * ((Cmax + 1) * K ^ 4) + tgMax + gszMax ^ 2 - 1)
      (2 ^ 19 * K - 100 + sgMax + 2 * gszMax) ∧
    (Val.nat next).bitSize ≤ 2 ^ 19 * K - 100 + sgMax + 2 * gszMax := by
  intro K L M next; have hK_pos : 1 ≤ K := Nat.succ_pos w.length
  have h12 : 1 ≤ K * K := Nat.mul_pos hK_pos hK_pos
  have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K hK_pos; have hK24 : K * K ≤ K ^ 4 := pow2_le_pow4 hK_pos
  have hK2_U4 : K * K ≤ (Cmax + 1) * K ^ 4 := Nat.le_trans hK24 (Nat.le_mul_of_pos_left _ (by omega))
  have hM_le : M ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hL_le : L ≤ w.length := Nat.le_of_lt_succ (by have : L < 2 ^ L := Nat.lt_two_pow_self; omega)
  have hn_le : n ≤ L := (by omega)
  have hsum_pow : sumAcc ≤ 2 ^ (5 * K + 2) := by
    have hk1 : n + 1 ≤ 2 ^ K := Nat.le_trans (by omega : n + 1 ≤ K) (Nat.le_of_lt Nat.lt_two_pow_self)
    calc sumAcc ≤ (n + 1) * 2 ^ (4 * K + 2) := hinv
      _ ≤ 2 ^ K * 2 ^ (4 * K + 2) := Nat.mul_le_mul_right _ hk1
      _ = 2 ^ (5 * K + 2) := by rw [← Nat.pow_add]; congr 1; omega
  have hp_le : 2 ^ n ≤ M := Nat.pow_le_pow_right (by decide) hn_le; have hE_le : sizeB2Exp n ≤ 2 ^ n := sizeB2Exp_le n
  have hcomp_le : sizeB2Comp gfn n w ≤ 2 ^ (2 * K + 1) :=
    Nat.le_trans (sizeB2Comp_le_pow gfn n w) (Nat.pow_le_pow_right (by decide) (by omega))
  have hwt_le : 2 ^ ((L - n) + (M - sizeB2Exp n)) ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by decide) (by omega)
  have hterm_le : sizeB2Comp gfn n w * 2 ^ ((L - n) + (M - sizeB2Exp n)) ≤ 2 ^ (4 * K + 2) := by
    calc _ ≤ 2 ^ (2 * K + 1) * 2 ^ (2 * K) := Nat.mul_le_mul hcomp_le hwt_le
      _ = 2 ^ (4 * K + 1) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (4 * K + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hnext_inv : next ≤ (n + 1 + 1) * 2 ^ (4 * K + 2) := by
    dsimp only [next]; rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hinv hterm_le
  have hnext_pow : next ≤ 2 ^ (5 * K + 3) := by
    have hk2 : n + 2 ≤ 2 ^ (K + 1) := Nat.le_trans (by omega : n + 2 ≤ K + 1) (Nat.le_of_lt Nat.lt_two_pow_self)
    calc _ ≤ (n + 2) * 2 ^ (4 * K + 2) := hnext_inv
      _ ≤ 2 ^ (K + 1) * 2 ^ (4 * K + 2) := Nat.mul_le_mul_right _ hk2
      _ = 2 ^ (5 * K + 3) := by rw [← Nat.pow_add]; congr 1; omega
  set p := 2 ^ n; set E := sizeB2Exp n; set comp := sizeB2Comp gfn n w; set wt := 2 ^ ((L - n) + (M - E))
  have hsz0 := nat_size_0; have hsz2 := nat_size_2; have hsz6 := nat_size_6
  have hsz_L : L.size ≤ K := Nat.le_trans (nat_size_le_self L) (by omega)
  have hsz_M : M.size ≤ K := Nat.le_trans (nat_size_le_self M) hM_le
  have hsz_n : n.size ≤ K := Nat.le_trans (nat_size_le_self n) (by omega)
  have hsz_p : p.size ≤ K := Nat.le_trans (nat_size_le_self p) (by omega)
  have hsz_E : E.size ≤ K := Nat.le_trans (nat_size_le_self E) (by omega)
  have hsz_sum : sumAcc.size ≤ 5 * K + 3 := nat_size_of_le_pow hsum_pow
  have hsz_comp : comp.size ≤ 2 * K + 2 := nat_size_of_le_pow hcomp_le
  have hsz_wt : wt.size ≤ 2 * K + 1 := nat_size_of_le_pow hwt_le
  have hsz_term : (comp * wt).size ≤ 4 * K + 3 := nat_size_of_le_pow hterm_le
  have hsz_next : next.size ≤ 5 * K + 4 := nat_size_of_le_pow hnext_pow
  have hsz_next' : (sumAcc + comp * wt).size ≤ 5 * K + 4 := hsz_next
  let eN : List Val := [Val.nat n, Val.nat sumAcc, Val.nat M, Val.nat L, Val.bits w]
  let eP : List Val := Val.nat p :: eN; let eE : List Val := Val.nat E :: eP; let eC : List Val := Val.nat comp :: eE
  have heN : Val.envBitSize eN ≤ 10 * K + 8 := by simp only [eN, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
  have heP : Val.envBitSize eP ≤ 11 * K + 9 := by simp only [eP, Val.envBitSize, Val.bitSize]; omega
  have heE : Val.envBitSize eE ≤ 12 * K + 10 := by simp only [eE, Val.envBitSize, Val.bitSize]; omega
  have heC : Val.envBitSize eC ≤ 15 * K + 13 := by simp only [eC, Val.envBitSize, Val.bitSize]; omega
  have hsz_2n : (2 ^ n).size ≤ K := hsz_p
  have hBp : Bounded (.pow (.constNat 2) (.var 0)) eN (.nat p) (16 * (K * K)) (24 * K) :=
    (Bounded.pow (Bounded.constNat 2 eN) (Bounded.var (env := eN) (k := 0) (v := .nat n) rfl)).mono
      (by have : (n + 1) * ((2 ^ n).size + 2) ≤ (1 * 3) * (K * K) :=
            mul_sq_coef 1 3 K (by clear * - hK_pos hn_le hL_le; omega) (by clear * - hK_pos hsz_2n; omega)
          simp only [Val.bitSize, hsz2]; clear * - this hsz_n hK_pos hK12; omega)
      (by simp only [Val.bitSize, hsz2]; clear * - heN hsz_n hsz_2n hK_pos; omega)
  have hBE : Bounded (.ite (.ltNat (.var 1) (.constNat 6)) (.constNat 0)
      (.sub (.var 0) (.pow (.constNat 2) (.sub (.var 1) (.constNat 2))))) eP (.nat E)
      (48 * (K * K)) (32 * K) := by
    have hlt := (Bounded.ltNat (Bounded.var (env := eP) (k := 1) (v := .nat n) rfl)
      (Bounded.constNat 6 eP)).mono
      (by simp only [Val.bitSize, hsz6]; omega : _ ≤ 16 * K) (by simp only [Val.bitSize, hsz6]; omega : _ ≤ 24 * K)
    refine (Bounded.ite hlt (v := .nat E) (tt := 4) (st := 24 * K) (te := 30 * (K * K)) (se := 28 * K)
      (fun h6 => ?_) (fun h6 => ?_)).mono (by omega) (by omega)
    · have hn6 : n < 6 := by simpa using h6
      rw [show E = 0 by simp [E, sizeB2Exp, hn6]]
      exact (Bounded.constNat 0 eP).mono (by simp only [hsz0]; omega) (by simp only [hsz0]; omega)
    · have hn6 : ¬ n < 6 := by intro h; simp [h] at h6
      rw [show E = p - 2 ^ (n - 2) by simp [E, sizeB2Exp, p, hn6]]
      have hsz_n2 : (n - 2).size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
      have hsz_2n2 : (2 ^ (n - 2)).size ≤ K :=
        Nat.le_trans (Nat.size_le_size (Nat.pow_le_pow_right (by decide) (by omega : n - 2 ≤ n))) hsz_p
      have hsub2 := (Bounded.sub (Bounded.var (env := eP) (k := 1) (v := .nat n) rfl)
        (Bounded.constNat 2 eP)).mono (by simp only [Val.bitSize, hsz2]; omega : _ ≤ 14 * K)
        (by simp only [Val.bitSize, hsz2]; omega : _ ≤ 24 * K)
      have hpow2 := (Bounded.pow (Bounded.constNat 2 eP) hsub2).mono
        (by have : (n - 2 + 1) * ((2 ^ (n - 2)).size + 2) ≤ (1 * 3) * (K * K) :=
              mul_sq_coef 1 3 K (by clear * - hK_pos hn_le hL_le; omega) (by clear * - hK_pos hsz_2n2; omega)
            simp only [hsz2]; clear * - this hK_pos hK12; omega : _ ≤ 22 * (K * K))
        (by simp only [hsz2]; clear * - heP hsz_2n2 hK_pos; omega : _ ≤ 26 * K)
      exact (Bounded.sub (Bounded.var (env := eP) (k := 0) (v := .nat p) rfl) hpow2).mono
        (by simp only [Val.bitSize]; omega)
        (by have : (p - 2 ^ (n - 2)).size ≤ K := Nat.le_trans (Nat.size_le_size (Nat.sub_le _ _)) hsz_p
            simp only [Val.bitSize]; omega)
  have hCact_le : (if 6 ≤ n ∧ gfn n ≤ 2 ^ n / (8 * n) then circuitCount n (gfn n) else 0) ≤ Cmax := by
    split_ifs with h
    · exact hCmax n hn_le h.1 h.2
    · exact Nat.zero_le _
  have htg_le : tg n ≤ tgMax := htgMax n hn_le; have hsg_le : sg n ≤ sgMax := hsgMax n hn_le
  have hgsz_le : (gfn n).size ≤ gszMax := hgszMax n hn_le
  have hgsz_sq : (gfn n).size ^ 2 ≤ gszMax ^ 2 := Nat.pow_le_pow_left hgsz_le 2
  have hBcomp := (sizeB2MartComp_bounded gfn gProg tg sg hgProg w n sumAcc hn_le hsum_pow).mono
    (by have h1 : ((if 6 ≤ n ∧ gfn n ≤ 2 ^ n / (8 * n) then circuitCount n (gfn n) else 0) + 1) * K ^ 4 ≤
            (Cmax + 1) * K ^ 4 := Nat.mul_le_mul_right _ (by omega)
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (2 ^ 53) h1) htg_le) hgsz_sq :
        _ ≤ 2 ^ 53 * ((Cmax + 1) * K ^ 4) + tgMax + gszMax ^ 2) (by omega : _ ≤ 2 ^ 18 * K + sgMax + 2 * gszMax)
  have hsz_ln : (L - n).size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
  have hsz_me : (M - E).size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
  have hsz_exp : ((L - n) + (M - E)).size ≤ 2 * K := Nat.le_trans (nat_size_le_self _) (by omega)
  have hBwt : Bounded (.pow (.constNat 2) (.add (.sub (.var 6) (.var 3)) (.sub (.var 5) (.var 1)))) eC
      (.nat wt) (64 * (K * K)) (40 * K) := by
    have hs1 := (Bounded.sub (Bounded.var (env := eC) (k := 6) (v := .nat L) rfl)
      (Bounded.var (env := eC) (k := 3) (v := .nat n) rfl)).mono
      (by simp only [Val.bitSize]; omega : _ ≤ 14 * K) (by simp only [Val.bitSize]; omega : _ ≤ 32 * K)
    have hs2 := (Bounded.sub (Bounded.var (env := eC) (k := 5) (v := .nat M) rfl)
      (Bounded.var (env := eC) (k := 1) (v := .nat E) rfl)).mono
      (by simp only [Val.bitSize]; omega : _ ≤ 14 * K) (by simp only [Val.bitSize]; omega : _ ≤ 32 * K)
    have ha := (Bounded.add hs1 hs2).mono (by omega : _ ≤ 34 * K) (by omega : _ ≤ 34 * K)
    exact (Bounded.pow (Bounded.constNat 2 eC) ha).mono
      (by have : ((L - n) + (M - E) + 1) * ((2 ^ ((L - n) + (M - E))).size + 2) ≤ (3 * 5) * (K * K) :=
            mul_sq_coef 3 5 K (by clear * - hK_pos hL_le hM_le; omega)
              (by have hwt' : (2 ^ ((L - n) + (M - E))).size ≤ 2 * K + 1 := hsz_wt
                  clear * - hK_pos hwt'; omega)
          simp only [hsz2]; clear * - this hsz_exp hK_pos hK12 h12; omega)
      (by have : (2 ^ ((L - n) + (M - E))).size ≤ 2 * K + 1 := hsz_wt
          simp only [hsz2]; clear * - this hsz_exp heC hK_pos; omega)
  have hBmul : Bounded (.mul (.var 0) (.pow (.constNat 2)
      (.add (.sub (.var 6) (.var 3)) (.sub (.var 5) (.var 1))))) eC
      (.nat (comp * wt)) (160 * (K * K)) (44 * K) :=
    (Bounded.mul (Bounded.var (env := eC) (k := 0) (v := .nat comp) rfl) hBwt).mono
      (by have : (comp.size + wt.size + 2) ^ 2 ≤ 81 * (K * K) :=
            sq_coef_le 9 K (by clear * - hK_pos hsz_comp hsz_wt; omega : _ ≤ 9 * K)
          simp only [Val.bitSize]; clear * - this hsz_comp hsz_wt hK_pos hK12; omega)
      (by simp only [Val.bitSize]; clear * - heC hsz_comp hsz_wt hsz_term hK_pos; omega)
  have hBadd : Bounded (.add (.var 4) (.mul (.var 0) (.pow (.constNat 2)
      (.add (.sub (.var 6) (.var 3)) (.sub (.var 5) (.var 1)))))) eC
      (.nat (sumAcc + comp * wt)) (200 * (K * K)) (48 * K) :=
    (Bounded.add (Bounded.var (env := eC) (k := 4) (v := .nat sumAcc) rfl) hBmul).mono
      (by simp only [Val.bitSize]; clear * - hsz_sum hsz_term hsz_next' hK_pos hK12 h12; omega)
      (by simp only [Val.bitSize]; clear * - heC hsz_sum hsz_term hsz_next' hK_pos; omega)
  have hbody : Bounded (sizeB2MartOuterBody gProg) eN (.nat next)
      (2 ^ 54 * ((Cmax + 1) * K ^ 4) + tgMax + gszMax ^ 2 - 1) (2 ^ 19 * K - 100 + sgMax + 2 * gszMax) :=
    (Bounded.letIn hBp (Bounded.letIn hBE (Bounded.letIn hBcomp hBadd))).mono
      (by have hrem : 16 * (K * K) + 48 * (K * K) + 200 * (K * K) + 4 ≤ 2 ^ 53 * ((Cmax + 1) * K ^ 4) :=
            le_two_pow_mul_of_ge16 (c := 300) (by clear * - hK_pos hK12 hK2_U4; omega) (by decide) (by decide)
          have hsum := add_le_two_pow_succ_mul (e := 53) (le_refl (2 ^ 53 * ((Cmax + 1) * K ^ 4))) hrem
          have hpos : 1 ≤ 2 ^ 53 * ((Cmax + 1) * K ^ 4) :=
            le_two_pow_mul_of_ge16 (c := 1) (by clear * - hK_pos hK12 hK2_U4; omega) (by decide) (by decide)
          generalize 2 ^ 53 * ((Cmax + 1) * K ^ 4) = X at hsum hpos ⊢
          generalize 2 ^ 54 * ((Cmax + 1) * K ^ 4) = Y at hsum ⊢; omega)
      (by simp only [Nat.add_assoc, max_add_le_iff]; clear * - hK_pos; repeat' apply And.intro <;> omega)
  exact ⟨hnext_inv, hbody, by simp only [Val.bitSize]; omega⟩

/-- Unified `Bounded` specification for `sizeB2MartProg gProg` in terms of the maximum active
circuit count `Cmax`, `tgMax`, `sgMax`, and `gszMax` over `n ≤ Nat.log 2 (w.length + 1)`. -/
private theorem sizeB2MartProg_bounded (gfn : Nat → Nat) (gProg : ResExpr) (tg sg : Nat → Nat)
    (hgProg : ∀ (n : Nat) (rest : List Val),
      Bounded gProg (Val.nat n :: rest) (.nat (gfn n)) (tg n) (Val.envBitSize rest + sg n))
    (w : Prefix) (Cmax tgMax sgMax gszMax : Nat)
    (hCmax : ∀ n ≤ Nat.log 2 (w.length + 1), 6 ≤ n → gfn n ≤ 2 ^ n / (8 * n) → circuitCount n (gfn n) ≤ Cmax)
    (htgMax : ∀ n ≤ Nat.log 2 (w.length + 1), tg n ≤ tgMax)
    (hsgMax : ∀ n ≤ Nat.log 2 (w.length + 1), sg n ≤ sgMax)
    (hgszMax : ∀ n ≤ Nat.log 2 (w.length + 1), (gfn n).size ≤ gszMax) :
    let dS : Martingale := mkLogTruncSumMartingale (sizeB2Comp gfn) sizeB2Exp
      (sizeB2Comp_cons gfn) (sizeB2Comp_inact gfn)
    let K := w.length + 1
    Bounded (sizeB2MartProg gProg) [Val.bits w] (.rat (dS.d w))
      (2 ^ 55 * ((Cmax + 1) * K ^ 5) + K * (tgMax + gszMax ^ 2))
      (2 ^ 19 * K + sgMax + 2 * gszMax) := by
  intro dS K; set L := Nat.log 2 (w.length + 1); set M := 2 ^ L; let envW : List Val := [Val.bits w]
  let envL : List Val := [Val.nat L, Val.bits w]; let envM : List Val := [Val.nat M, Val.nat L, Val.bits w]
  have hK_pos : 1 ≤ K := Nat.succ_pos w.length
  have hK_pow : ∀ a b, a ≤ b → K ^ a ≤ K ^ b := fun a b hab => Nat.pow_le_pow_right hK_pos hab
  have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K hK_pos
  have hK14 : K ≤ K ^ 4 := by simpa using hK_pow 1 4 (by decide)
  have hK24 : K * K ≤ K ^ 4 := by rw [← Nat.pow_two]; exact hK_pow 2 4 (by decide)
  have hK15 : K ≤ K ^ 5 := by simpa using hK_pow 1 5 (by decide)
  have hK25 : K * K ≤ K ^ 5 := by rw [← Nat.pow_two]; exact hK_pow 2 5 (by decide)
  have hK45 : K ^ 4 ≤ K ^ 5 := hK_pow 4 5 (by decide); have h12 : 1 ≤ K * K := Nat.mul_pos hK_pos hK_pos
  have h14 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK_pos; have h15 : 1 ≤ K ^ 5 := Nat.one_le_pow _ _ hK_pos
  have hK2_U4 : K * K ≤ (Cmax + 1) * K ^ 4 := Nat.le_trans hK24 (Nat.le_mul_of_pos_left _ (by omega))
  have hK2_U5 : K * K ≤ (Cmax + 1) * K ^ 5 := Nat.le_trans hK25 (Nat.le_mul_of_pos_left _ (by omega))
  have hM_le : M ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hL_le : L ≤ w.length := Nat.le_of_lt_succ (by
    have : L < 2 ^ L := Nat.lt_two_pow_self; omega)
  have hsz0 : (0 : Nat).size = 0 := (by decide); have hsz1 : (1 : Nat).size = 1 := (by decide)
  have hsz2 : (2 : Nat).size = 2 := (by decide); have hsz6 : (6 : Nat).size = 3 := (by decide)
  have hsz_wl : w.length.size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
  have hsz_K : K.size ≤ K := nat_size_le_self K; have hsz_wl1 : (w.length + 1).size ≤ K := hsz_K
  have hsz_L : L.size ≤ K := Nat.le_trans (nat_size_le_self L) (by omega)
  have hsz_L1 : (L + 1).size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
  have hsz_M : M.size ≤ K := Nat.le_trans (nat_size_le_self M) hM_le; have hsz_2L : (2 ^ L).size ≤ K := hsz_M
  have hsz_2M : (2 ^ M).size ≤ K + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  have henvW : Val.envBitSize envW = K := by simp [envW, Val.envBitSize, Val.bitSize, K]
  have henvL : Val.envBitSize envL ≤ 2 * K + 1 := by simp [envL, Val.envBitSize, Val.bitSize, K]; omega
  have henvM : Val.envBitSize envM ≤ 3 * K + 2 := by simp [envM, Val.envBitSize, Val.bitSize, K]; omega
  have hBL : Bounded (.log2 (.add (.bitsLen (.var 0)) (.constNat 1))) envW (.nat L) (20 * K) (16 * K) := by
    have hlen := (Bounded.bitsLen (Bounded.var (env := envW) (k := 0) (v := .bits w) rfl)).mono
      (by simp only [Val.bitSize]; omega : _ ≤ 4 * K) (by simp only [Val.bitSize]; omega : _ ≤ 4 * K)
    have hadd := (Bounded.add hlen (Bounded.constNat 1 envW)).mono
      (by simp only [hsz1]; omega : _ ≤ 12 * K) (by simp only [hsz1]; omega : _ ≤ 8 * K)
    have hsz_log : (Nat.log 2 (w.length + 1)).size ≤ K := hsz_L; exact (Bounded.log2 hadd).mono (by omega) (by omega)
  have hBM : Bounded (.pow (.constNat 2) (.var 0)) envL (.nat M) (16 * (K * K)) (12 * K) :=
    (Bounded.pow (Bounded.constNat 2 envL) (Bounded.var (env := envL) (k := 0) (v := .nat L) rfl)).mono
      (by have : (L + 1) * ((2 ^ L).size + 2) ≤ (1 * 3) * (K * K) :=
            mul_sq_coef 1 3 K (by clear * - hK_pos hL_le; omega) (by clear * - hK_pos hsz_2L; omega)
          simp only [Val.bitSize, hsz2]; clear * - this hsz_L hK_pos hK12; omega)
      (by simp only [Val.bitSize, hsz2]; clear * - henvL hsz_L hsz_2L hK_pos; omega)
  have hnO : Bounded (.add (.var 1) (.constNat 1)) envM (.nat (L + 1)) (12 * K) (12 * K) :=
    (Bounded.add (Bounded.var (env := envM) (k := 1) (v := .nat L) rfl) (Bounded.constNat 1 envM)).mono
      (by simp only [Val.bitSize, hsz1]; clear * - hsz_L hsz_L1 hK_pos; omega)
      (by simp only [Val.bitSize, hsz1]; clear * - henvM hsz_L hsz_L1 hK_pos; omega)
  have hiO : Bounded (.pow (.constNat 2) (.var 0)) envM (.nat (2 ^ M)) (16 * (K * K)) (12 * K) :=
    (Bounded.pow (Bounded.constNat 2 envM) (Bounded.var (env := envM) (k := 0) (v := .nat M) rfl)).mono
      (by have : (M + 1) * ((2 ^ M).size + 2) ≤ (2 * 4) * (K * K) :=
            mul_sq_coef 2 4 K (by clear * - hK_pos hM_le; omega) (by clear * - hK_pos hsz_2M; omega)
          simp only [Val.bitSize, hsz2]; clear * - this hsz_M hK_pos hK12; omega)
      (by simp only [Val.bitSize, hsz2]; clear * - henvM hsz_M hsz_2M hK_pos; omega)
  have hOuter : Bounded (.loop (.add (.var 1) (.constNat 1)) (.pow (.constNat 2) (.var 0))
      (sizeB2MartOuterBody gProg)) envM
      (.nat ((List.range (L + 1)).foldl
        (fun a n => a + sizeB2Comp gfn n w * 2 ^ ((L - n) + (M - sizeB2Exp n))) (2 ^ M)))
      (12 * K + 16 * (K * K) + 2 + (L + 1) * (2 ^ 54 * ((Cmax + 1) * K ^ 4) + tgMax + gszMax ^ 2 - 1 + 1))
      (max (2 ^ 19 * K - 100 + sgMax + 2 * gszMax) (Val.envBitSize envM) + 1) :=
    Bounded.loop (α := Nat) (init := 2 ^ M) Val.nat
      (fun n a => a + sizeB2Comp gfn n w * 2 ^ ((L - n) + (M - sizeB2Exp n)))
      (fun k a => a ≤ (k + 1) * 2 ^ (4 * K + 2))
      (2 ^ 54 * ((Cmax + 1) * K ^ 4) + tgMax + gszMax ^ 2 - 1) (2 ^ 19 * K - 100 + sgMax + 2 * gszMax)
      hnO hiO
      (by simp only [Nat.zero_add, Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by clear * - hM_le; omega))
      (by clear * - henvM hK_pos; omega)
      (by simp only [Val.bitSize]; clear * - hsz_2M hK_pos; omega) (fun n sumAcc hn hinv =>
        sizeB2MartOuterStep_bounded gfn gProg tg sg hgProg w Cmax tgMax sgMax gszMax n sumAcc
          hCmax htgMax hsgMax hgszMax hn hinv)
  set num := (List.range (L + 1)).foldl
    (fun a n => a + sizeB2Comp gfn n w * 2 ^ ((L - n) + (M - sizeB2Exp n))) (2 ^ M)
  have hnum_le : num ≤ 2 ^ (5 * K + 3) := sizeB2Mart_num_le gfn w
  have hsz_num : num.size ≤ 5 * K + 4 := nat_size_of_le_pow hnum_le
  have hsz_den : (2 ^ (L + 1 + M)).size ≤ 2 * K + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  have hdenB : Bounded (.pow (.constNat 2) (.add (.add (.var 1) (.constNat 1)) (.var 0))) envM
      (.nat (2 ^ (L + 1 + M))) (48 * (K * K)) (28 * K) := by
    have ha := (Bounded.add hnO (Bounded.var (env := envM) (k := 0) (v := .nat M) rfl)).mono
      (by have : (L + 1 + M).size ≤ 2 * K := Nat.le_trans (nat_size_le_self _) (by clear * - hL_le hM_le; omega)
          simp only [Val.bitSize]; clear * - this hsz_M hK_pos; omega : _ ≤ 20 * K)
      (by have : (L + 1 + M).size ≤ 2 * K := Nat.le_trans (nat_size_le_self _) (by clear * - hL_le hM_le; omega)
          simp only [Val.bitSize]; clear * - this hsz_M henvM hK_pos; omega : _ ≤ 20 * K)
    exact (Bounded.pow (Bounded.constNat 2 envM) ha).mono
      (by have : (L + 1 + M + 1) * ((2 ^ (L + 1 + M)).size + 2) ≤ (3 * 5) * (K * K) :=
            mul_sq_coef 3 5 K (by clear * - hK_pos hL_le hM_le; omega) (by clear * - hK_pos hsz_den; omega)
          simp only [hsz2]; clear * - this hK_pos hK12; omega)
      (by simp only [hsz2]; clear * - henvM hsz_den hK_pos; omega)
  have hLmul : (L + 1) * (2 ^ 54 * ((Cmax + 1) * K ^ 4) + tgMax + gszMax ^ 2 - 1 + 1) ≤
      2 ^ 54 * ((Cmax + 1) * K ^ 5) + K * (tgMax + gszMax ^ 2) := by
    have hpos : 1 ≤ 2 ^ 54 * ((Cmax + 1) * K ^ 4) := le_two_pow_mul_of_ge16 (c := 1) (by omega) (by decide) (by decide)
    have h2 : 2 ^ 54 * ((Cmax + 1) * K ^ 4) + tgMax + gszMax ^ 2 - 1 + 1 =
        2 ^ 54 * ((Cmax + 1) * K ^ 4) + (tgMax + gszMax ^ 2) := by
      generalize 2 ^ 54 * ((Cmax + 1) * K ^ 4) = X at hpos ⊢; omega
    rw [h2]
    calc (L + 1) * (2 ^ 54 * ((Cmax + 1) * K ^ 4) + (tgMax + gszMax ^ 2))
        ≤ K * (2 ^ 54 * ((Cmax + 1) * K ^ 4) + (tgMax + gszMax ^ 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ 54 * ((Cmax + 1) * K ^ 5) + K * (tgMax + gszMax ^ 2) := by
        rw [Nat.mul_add, Nat.mul_left_comm K (2 ^ 54), Nat.mul_left_comm K (Cmax + 1), Nat.mul_comm K (K ^ 4),
          ← Nat.pow_succ]
  have hOuter' : Bounded (.loop (.add (.var 1) (.constNat 1)) (.pow (.constNat 2) (.var 0)) (sizeB2MartOuterBody gProg))
      envM (.nat num) (2 ^ 54 * ((Cmax + 1) * K ^ 5) + K * (tgMax + gszMax ^ 2) + 32 * (K * K))
      (2 ^ 19 * K - 80 + sgMax + 2 * gszMax) :=
    hOuter.mono (by generalize 2 ^ 54 * ((Cmax + 1) * K ^ 5) = X at hLmul ⊢
                    generalize 2 ^ 54 * ((Cmax + 1) * K ^ 4) = Y at hLmul ⊢
                    clear * - hLmul hK12; omega) (by clear * - henvM hK_pos; omega)
  have hdiv : Bounded (.ratDivNat
      (.loop (.add (.var 1) (.constNat 1)) (.pow (.constNat 2) (.var 0)) (sizeB2MartOuterBody gProg))
      (.pow (.constNat 2) (.add (.add (.var 1) (.constNat 1)) (.var 0)))) envM
      (.rat ((num : Rat) / ((2 ^ (L + 1 + M) : Nat) : Rat)))
      (2 ^ 54 * ((Cmax + 1) * K ^ 5) + K * (tgMax + gszMax ^ 2) + 400 * (K * K))
      (2 ^ 19 * K - 40 + sgMax + 2 * gszMax) :=
    (Bounded.ratDivNat (Nat.ne_of_gt Nat.one_le_two_pow) hOuter' hdenB).mono
      (by have : (num.size + (2 ^ (L + 1 + M)).size + 2) ^ 2 ≤ 225 * (K * K) :=
            sq_coef_le 15 K (by clear * - hK_pos hsz_num hsz_den; omega : _ ≤ 15 * K)
          generalize 2 ^ 54 * ((Cmax + 1) * K ^ 5) = X; clear * - this h12; omega)
      (by clear * - henvM hsz_num hsz_den hK_pos; omega)
  have hfull : Bounded (sizeB2MartProg gProg) [Val.bits w]
      (.rat ((num : Rat) / ((2 ^ (L + 1 + M) : Nat) : Rat)))
      (2 ^ 55 * ((Cmax + 1) * K ^ 5) + K * (tgMax + gszMax ^ 2))
      (2 ^ 19 * K + sgMax + 2 * gszMax) :=
    (Bounded.letIn hBL (Bounded.letIn hBM hdiv)).mono
      (by clear * - hK_pos h12 hK12 hK15 hK25 hK2_U5
          have hrem : 20 * K + 16 * (K * K) + 400 * (K * K) + 2 ≤ 2 ^ 54 * ((Cmax + 1) * K ^ 5) :=
            le_two_pow_mul_of_ge16 (c := 500) (by omega) (by decide) (by decide)
          have hsum := add_le_two_pow_succ_mul (e := 54) (le_refl (2 ^ 54 * ((Cmax + 1) * K ^ 5))) hrem
          exact let2_time_le hsum)
      (by simp only [Nat.add_assoc, max_add_le_iff]; clear * - hK_pos; repeat' apply And.intro <;> omega)
  have hdS_eq : dS.d w = (num : Rat) / ((2 ^ (L + 1 + M) : Nat) : Rat) := by
    have hls := logSumRat_eq_div (sizeB2Comp gfn) sizeB2Exp w M (fun n hn =>
      Nat.le_trans (sizeB2Exp_le n) (Nat.pow_le_pow_right (by decide) hn))
    dsimp only [dS, mkLogTruncSumMartingale] at hls ⊢; have hshift : num = 2 ^ M + (List.range (L + 1)).foldl
        (fun a n => a + sizeB2Comp gfn n w * 2 ^ ((L - n) + (M - sizeB2Exp n))) 0 :=
      foldl_add_shift _ _ (2 ^ M)
    dsimp only [L, M] at hshift ⊢; rw [← hshift] at hls; exact hls
  rw [← hdS_eq] at hfull; exact hfull

/-! ### Flagship Theorem 2B: `SIZE_B2` Abundance in `p_2`/`EXP` and `pspace`/`ESPACE` -/

/-- Helper: `sizeB2Comp gfn` martingale succeeds on every `A ∈ SIZE_B2 gfn` whenever `gfn n ≤ 2 ^ n / (8 * n)`
eventually. -/
private theorem sizeB2Mart_succeeds (gfn : Nat → Nat)
    (hevent : ∃ N₁ : Nat, ∀ n ≥ N₁, gfn n ≤ 2 ^ n / (8 * n))
    {A : CantorSeq} (hA : A ∈ SIZE_B2 gfn) :
    Succeeds (mkLogTruncSumMartingale (sizeB2Comp gfn) sizeB2Exp
      (sizeB2Comp_cons gfn) (sizeB2Comp_inact gfn)).d A := by
  rcases hevent with ⟨N₁, hN₁⟩; rcases hA with ⟨N₀, hN₀⟩; intro M; set n := max (max N₀ N₁) (max M 6)
  have hn6 : 6 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hnM : M ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _); have hG : gfn n ≤ 2 ^ n / (8 * n) := hN₁ n hn1
  set w := charPrefix A (sliceStart (n + 1)); have hwl : w.length = sliceStart (n + 1) := charPrefix_length A _
  have hlog : Nat.log 2 (w.length + 1) = n + 1 := by
    rw [hwl]; dsimp only [sliceStart]; have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    rw [show 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) by omega, Nat.log_pow (by decide)]
  have halive : 1 ≤ aliveB2 n (gfn n) (2 ^ n) w :=
    aliveB2_pos_of_hasB2Size (by omega) (hN₀ n hn0) (extends_charPrefix A _) (by omega)
  have hmin : min (w.length - sliceStart n) (2 ^ n) = 2 ^ n := by
    rw [hwl]; dsimp only [sliceStart]; rw [Nat.pow_succ]; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
  have hcomp_ge : 2 ^ (2 ^ n) ≤ sizeB2Comp gfn n w := by
    dsimp only [sizeB2Comp]; simp only [show ¬ n < 6 by omega, hG, ↓reduceIte, hmin]
    have : 2 ^ (2 ^ n) ≤ aliveB2 n (gfn n) (2 ^ n) w * 2 ^ (2 ^ n) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ (2 ^ n)) halive
    omega
  have hge := logSumRat_ge_component (sizeB2Comp gfn) sizeB2Exp (w := w) (n := n) (by omega)
  have hE : sizeB2Exp n = 2 ^ n - 2 ^ (n - 2) := by
    dsimp only [sizeB2Exp]; simp only [show ¬ n < 6 by omega, ↓reduceIte]
  have h2n2 : 2 * n + 1 ≤ 2 ^ (n - 2) := by
    have haux : ∀ m, 6 ≤ m → 2 * m + 1 ≤ 2 ^ (m - 2) := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have : k + 1 - 2 = (k - 2) + 1 := (by omega); rw [this, Nat.pow_succ]; omega
    exact haux n hn6
  have h2n2_le : 2 ^ (n - 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hdom : M * 2 ^ (n + 1 + sizeB2Exp n) ≤ 2 ^ (2 ^ n) := by
    have hMn : M ≤ 2 ^ n := Nat.le_trans hnM (Nat.le_of_lt Nat.lt_two_pow_self)
    calc M * 2 ^ (n + 1 + sizeB2Exp n)
        ≤ 2 ^ n * 2 ^ (n + 1 + sizeB2Exp n) := Nat.mul_le_mul_right _ hMn
      _ = 2 ^ (2 * n + 1 + (2 ^ n - 2 ^ (n - 2))) := by rw [← Nat.pow_add, hE]; congr 1; omega
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨sliceStart (n + 1), ?_⟩
  have hpos : (0 : Rat) < ((2 ^ (n + 1 + sizeB2Exp n) : Nat) : Rat) := Nat.cast_pos.mpr Nat.one_le_two_pow
  have hM : (M : Rat) ≤ (sizeB2Comp gfn n w : Rat) / ((2 ^ (n + 1 + sizeB2Exp n) : Nat) : Rat) := by
    rw [le_div_iff₀ hpos]
    exact_mod_cast Nat.le_trans hdom hcomp_ge
  exact le_trans hM hge

/-- Helper: `sizeB2Avoid gfn` avoids `SIZE_B2 gfn` whenever `gfn n ≤ 2 ^ n / (8 * n)` eventually. -/
private theorem sizeB2_isMeager_of_inFamilyClass (gfn : Nat → Nat) (Δ : ResourceBound)
    (hevent : ∃ N₁ : Nat, ∀ n ≥ N₁, gfn n ≤ 2 ^ n / (8 * n))
    (hfam : InFamilyClass Δ (sizeB2Avoid gfn)) :
    IsMeager Δ (SIZE_B2 gfn) := by
  rcases hevent with ⟨N₁, hN₁⟩
  let Xseq : Nat → Set CantorSeq := fun i =>
    { A ∈ SIZE_B2 gfn | ∀ n ≥ Nat.log 2 (i + 1) + 6,
        NearMaxCircuitAndLinearBounds.HasB2Size (langOfSeq A) n (gfn n) ∧ gfn n ≤ 2 ^ n / (8 * n) }
  refine ⟨sizeB2Avoid gfn, Xseq, fun i w => (sizeB2Avoid_spec gfn i w).1, hfam, ?_, ?_⟩
  · intro A hA
    rcases hA with ⟨N₀, hN₀⟩; set N := max N₀ N₁
    refine ⟨2 ^ N, ⟨⟨N₀, hN₀⟩, fun n hn => ?_⟩⟩
    have hlog : N ≤ Nat.log 2 (2 ^ N + 1) := Nat.le_log_of_pow_le (by decide) (by omega)
    exact ⟨hN₀ n (by omega), hN₁ n (by omega)⟩
  · intro i w A hA hExt
    have hls := linearSliceIndex_spec i w.length; set n := (natToWord (i + w.length + 1)).length + 6
    have hn_bound : Nat.log 2 (i + 1) + 6 ≤ n := by have := hls.2.1; clear * - this; omega
    obtain ⟨hsz, hG⟩ := hA.2 n hn_bound
    obtain ⟨hlen, halive0⟩ := (sizeB2Avoid_spec gfn i w).2 hG
    change (sizeB2Avoid gfn i w).length = sliceStart (n + 1) at hlen
    change aliveB2 n (gfn n) (2 ^ n) (sizeB2Avoid gfn i w) = 0 at halive0
    have halive1 := aliveB2_pos_of_hasB2Size (by omega : 1 ≤ n) hsz hExt (by omega); omega

/-- **Flagship Theorem 2B-1 (`lutz90_poly_circuits_p2_meager_and_measure_zero`):**
For every fixed polynomial degree `k`, the class `SIZE_B2 (fun n => n ^ k)` of languages with
`n ^ k`-gate `B_2` circuits is both `p_2`-meager and `p_2`-measure zero. Consequently, `EXP` is
not contained in `SIZE_B2 (fun n => n ^ k)` for any fixed `k`. -/
theorem lutz90_poly_circuits_p2_meager_and_measure_zero (k : Nat) :
    IsMeager .p2 (SIZE_B2 (fun n => n ^ k)) ∧
    IsMeasureZero .p2 (SIZE_B2 (fun n => n ^ k)) := by
  set gfn : Nat → Nat := fun n => n ^ k; set gProg : ResExpr := .pow (.var 0) (.constNat k)
  have hevent : ∃ N₁ : Nat, ∀ n ≥ N₁, gfn n ≤ 2 ^ n / (8 * n) := by
    obtain ⟨N₀, hN₀⟩ := exists_poly_lt_two_pow 8 (k + 1)
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn; have hlt := hN₀ n (le_trans (le_max_left _ _) hn)
    have hmul : 8 * n * n ^ k ≤ 8 * (n + 1) ^ (k + 1) := by
      have h1 : n * n ^ k = n ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : n ^ (k + 1) ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
      calc 8 * n * n ^ k = 8 * (n * n ^ k) := Nat.mul_assoc 8 n (n ^ k)
        _ = 8 * n ^ (k + 1) := by rw [h1]
        _ ≤ 8 * (n + 1) ^ (k + 1) := Nat.mul_le_mul_left 8 h2
    dsimp only [gfn]; exact (Nat.le_div_iff_mul_le (by omega : 0 < 8 * n)).mpr (by rw [Nat.mul_comm]; omega)
  have hgProg : ∀ (n : Nat) (rest : List Val),
      Bounded gProg (Val.nat n :: rest) (.nat (gfn n))
        ((k + 1) * (k * n + 5) + n + k + 10) (Val.envBitSize rest + ((k + 1) * n + k + 10)) := by
    intro n rest; let env := Val.nat n :: rest; have hsz_n : n.size ≤ n := nat_size_le_self n
    have hsz_k : k.size ≤ k := nat_size_le_self k
    have hnk_sz : (n ^ k).size ≤ k * n + 1 := by
      apply Nat.size_le.mpr
      have h1 : n < 2 ^ n := Nat.lt_two_pow_self
      calc n ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt h1) k
        _ = 2 ^ (k * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ < 2 ^ (k * n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have henv : Val.envBitSize env ≤ Val.envBitSize rest + n + 1 := by
      simp only [env, Val.envBitSize, Val.bitSize]; omega
    exact (Bounded.pow (Bounded.var (env := env) (k := 0) (v := .nat n) rfl)
      (Bounded.constNat k env)).mono
      (by have : (k + 1) * ((n ^ k).size + 2) ≤ (k + 1) * (k * n + 5) :=
            Nat.mul_le_mul_left (k + 1) (by omega)
          simp only [Val.bitSize]; omega)
      (by have : k * n + n = (k + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
          simp only [Val.bitSize]; omega)
  -- Helper: quasipolynomial bound for `2^A * (C + 1) * K^6 + ...` when `n ≤ L + 6`, `K ≤ 2^(L + 2)`
  have hqpoly : ∀ (L n : Nat), n ≤ L + 6 →
      circuitCount n (gfn n) ≤ 2 ^ (100 * (L + 7) ^ (2 * k + 2)) := by
    intro L n hn; have hcoarse := circuitCount_le_two_pow_coarse n (gfn n); set R := L + 7
    have hR1 : 1 ≤ R := (by omega); have hnR : n ≤ R := (by omega)
    have hG_R : gfn n ≤ R ^ k := Nat.pow_le_pow_left hnR k
    have hW_R : n + gfn n ≤ 2 * R ^ (k + 1) := by
      have h1 : n ≤ R ^ (k + 1) := by
        have : 1 ≤ R ^ k := Nat.one_le_pow _ _ hR1
        rw [Nat.pow_succ]; exact Nat.le_trans hnR (Nat.le_mul_of_pos_left R this)
      have h2 : R ^ k ≤ R ^ (k + 1) := Nat.pow_le_pow_right hR1 (by omega); omega
    have hexp : 2 * (n + gfn n) + 2 + gfn n * (4 + 2 * (n + gfn n)) ≤ 100 * R ^ (2 * k + 2) := by
      have h1 : 1 ≤ R ^ (2 * k + 2) := Nat.one_le_pow _ _ hR1
      have h2 : R ^ (k + 1) ≤ R ^ (2 * k + 2) := Nat.pow_le_pow_right hR1 (by omega)
      have h3 : gfn n * (4 + 2 * (n + gfn n)) ≤ R ^ k * (8 * R ^ (k + 1)) := by
        have : 4 + 2 * (n + gfn n) ≤ 8 * R ^ (k + 1) := by have : 1 ≤ R ^ (k + 1) := Nat.one_le_pow _ _ hR1; omega
        exact Nat.mul_le_mul hG_R this
      have h4 : R ^ k * (8 * R ^ (k + 1)) ≤ 8 * R ^ (2 * k + 2) := by
        calc R ^ k * (8 * R ^ (k + 1)) = 8 * (R ^ k * R ^ (k + 1)) := Nat.mul_left_comm (R ^ k) 8 _
          _ = 8 * R ^ (2 * k + 1) := by rw [← Nat.pow_add]; congr 2; omega
          _ ≤ 8 * R ^ (2 * k + 2) := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hR1 (by omega))
      omega
    exact Nat.le_trans hcoarse (Nat.pow_le_pow_right (by decide) hexp)
  have hR_le : ∀ L : Nat, (L + 7) ^ (2 * k + 2) ≤ 7 ^ (2 * k + 2) * (L + 1) ^ (2 * k + 2) := fun L => by
    have : L + 7 ≤ 7 * (L + 1) := (by omega)
    calc (L + 7) ^ (2 * k + 2) ≤ (7 * (L + 1)) ^ (2 * k + 2) := Nat.pow_le_pow_left this _
      _ = 7 ^ (2 * k + 2) * (L + 1) ^ (2 * k + 2) := Nat.mul_pow 7 (L + 1) _
  set D := 2 * k + 2; set C0 := 200 * 7 ^ D + 200 * (k + 1) ^ 2 + 200
  constructor
  · apply sizeB2_isMeager_of_inFamilyClass gfn .p2 hevent
    refine ⟨sizeB2AvoidProg gProg, C0, D, fun i w => ?_⟩
    have hb := sizeB2AvoidProg_bounded gfn gProg
      (fun n => (k + 1) * (k * n + 5) + n + k + 10)
      (fun n => (k + 1) * n + k + 10) hgProg i w
    dsimp only at hb; set m := i + w.length; set L := Nat.log 2 (m + 2); set n := (natToWord (m + 1)).length + 6
    set K := m + 2; have hK_pow : K < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) K
    have hn_eq : n = L + 6 := by dsimp only [n, L, m]; rw [natToWord_length]
    have hL1_pos : 1 ≤ L + 1 := Nat.succ_pos L
    have hL1_D : L + 1 ≤ (L + 1) ^ D := by
      have : 1 ≤ D := (by omega); exact Nat.le_self_pow (by omega) (L + 1)
    have h1_D : 1 ≤ (L + 1) ^ D := Nat.one_le_pow _ _ hL1_pos
    have hCact_le : (if gfn n ≤ 2 ^ n / (8 * n) then circuitCount n (gfn n) else 0) + 1 ≤
        2 ^ (100 * 7 ^ D * (L + 1) ^ D + 1) := by
      have h1 : (if gfn n ≤ 2 ^ n / (8 * n) then circuitCount n (gfn n) else 0) ≤
          2 ^ (100 * 7 ^ D * (L + 1) ^ D) := by
        split_ifs
        · exact Nat.le_trans (hqpoly L n (by omega))
            (Nat.pow_le_pow_right (by decide) (by
              have := hR_le L; calc 100 * (L + 7) ^ D ≤ 100 * (7 ^ D * (L + 1) ^ D) := Nat.mul_le_mul_left 100 this
                _ = 100 * 7 ^ D * (L + 1) ^ D := (Nat.mul_assoc 100 (7 ^ D) _).symm))
        · exact Nat.zero_le _
      have h2 : 1 ≤ 2 ^ (100 * 7 ^ D * (L + 1) ^ D) := Nat.one_le_two_pow
      calc _ ≤ 2 ^ (100 * 7 ^ D * (L + 1) ^ D) + 2 ^ (100 * 7 ^ D * (L + 1) ^ D) := Nat.add_le_add h1 h2
        _ = 2 ^ (100 * 7 ^ D * (L + 1) ^ D + 1) := by rw [Nat.pow_succ]; omega
    have hK6 : K ^ 6 ≤ 2 ^ (6 * (L + 1)) := by
      calc K ^ 6 ≤ (2 ^ (L + 1)) ^ 6 := Nat.pow_le_pow_left (Nat.le_of_lt hK_pow) 6
        _ = 2 ^ (6 * (L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hgn_sz : (gfn n).size ≤ k * n + 1 := by
      apply Nat.size_le.mpr
      calc n ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) k
        _ = 2 ^ (k * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ < 2 ^ (k * n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have haux : ((k + 1) * (k * n + 5) + n + k + 10) + (gfn n).size ^ 2 ≤ 2 ^ (C0 * (L + 1) ^ D - 1) := by
      have hn_le7 : n ≤ 7 * (L + 1) := (by omega)
      have h1 : (k + 1) * (k * n + 5) + n + k + 10 ≤ 30 * (k + 1) ^ 2 * (L + 1) := by
        have hkn : k * n + 5 ≤ 12 * (k + 1) * (L + 1) := by
          have : k * n ≤ 7 * ((k + 1) * (L + 1)) := by rw [Nat.mul_left_comm 7]; exact Nat.mul_le_mul (by omega) hn_le7
          have h1L : 1 ≤ (k + 1) * (L + 1) := Nat.mul_pos (by omega) hL1_pos
          rw [Nat.mul_assoc 12]; omega
        have hmul : (k + 1) * (k * n + 5) ≤ 12 * (k + 1) ^ 2 * (L + 1) := by
          calc (k + 1) * (k * n + 5) ≤ (k + 1) * (12 * (k + 1) * (L + 1)) := Nat.mul_le_mul_left _ hkn
            _ = 12 * (k + 1) ^ 2 * (L + 1) := by rw [Nat.pow_two]; ac_rfl
        have h1b : n + k + 10 ≤ 18 * (k + 1) ^ 2 * (L + 1) := by
          have hbase : 1 ≤ (k + 1) * (L + 1) := Nat.mul_pos (by omega) hL1_pos
          have hk1 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by decide) _
          have hsq : (k + 1) * (L + 1) ≤ (k + 1) ^ 2 * (L + 1) := Nat.mul_le_mul_right _ hk1
          have hL_le : L + 1 ≤ (k + 1) ^ 2 * (L + 1) := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
          have hk_le : k + 1 ≤ (k + 1) ^ 2 * (L + 1) := Nat.le_trans hk1 (Nat.le_mul_of_pos_right _ hL1_pos)
          have h1_le : 1 ≤ (k + 1) ^ 2 * (L + 1) := le_trans hbase hsq; rw [Nat.mul_assoc 18]; omega
        rw [Nat.mul_assoc 30, Nat.mul_assoc 12, Nat.mul_assoc 18] at *; omega
      have h2 : (gfn n).size ^ 2 ≤ 64 * (k + 1) ^ 2 * (L + 1) ^ 2 := by
        have hgsz_le : (gfn n).size ≤ 8 * (k + 1) * (L + 1) := by
          have : k * n ≤ 7 * ((k + 1) * (L + 1)) := by rw [Nat.mul_left_comm 7]; exact Nat.mul_le_mul (by omega) hn_le7
          have h1L : 1 ≤ (k + 1) * (L + 1) := Nat.mul_pos (by omega) hL1_pos
          rw [Nat.mul_assoc 8]; omega
        calc (gfn n).size ^ 2 ≤ (8 * (k + 1) * (L + 1)) ^ 2 := Nat.pow_le_pow_left hgsz_le 2
          _ = 64 * (k + 1) ^ 2 * (L + 1) ^ 2 := by rw [Nat.mul_pow, Nat.mul_pow, show (8 : Nat) ^ 2 = 64 by decide]
      have hL2_D : (L + 1) ^ 2 ≤ (L + 1) ^ D := Nat.pow_le_pow_right hL1_pos (by omega)
      have htot : ((k + 1) * (k * n + 5) + n + k + 10) + (gfn n).size ^ 2 ≤
          100 * (k + 1) ^ 2 * (L + 1) ^ D := by
        have ht1 : 30 * ((k + 1) ^ 2 * (L + 1)) ≤ 30 * ((k + 1) ^ 2 * (L + 1) ^ D) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL1_D)
        have ht2 : 64 * ((k + 1) ^ 2 * (L + 1) ^ 2) ≤ 64 * ((k + 1) ^ 2 * (L + 1) ^ D) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL2_D)
        rw [Nat.mul_assoc 30] at h1; rw [Nat.mul_assoc 64] at h2; rw [Nat.mul_assoc 100]; omega
      have hexp_ge : 100 * (k + 1) ^ 2 * (L + 1) ^ D ≤ C0 * (L + 1) ^ D - 1 := by
        have hC0 : 100 * (k + 1) ^ 2 + 1 ≤ C0 := by dsimp only [C0]; omega
        have := Nat.mul_le_mul_right ((L + 1) ^ D) hC0; rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact Nat.le_trans htot (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by decide) hexp_ge))
    have hmain : 2 ^ 77 * (((if gfn n ≤ 2 ^ n / (8 * n) then circuitCount n (gfn n) else 0) + 1) * K ^ 6) ≤
        2 ^ (C0 * (L + 1) ^ D - 1) := by
      have hprod : 2 ^ 77 * (((if gfn n ≤ 2 ^ n / (8 * n) then circuitCount n (gfn n) else 0) + 1) * K ^ 6) ≤
          2 ^ (77 + (100 * 7 ^ D * (L + 1) ^ D + 1) + 6 * (L + 1)) := by
        calc _ ≤ 2 ^ 77 * (2 ^ (100 * 7 ^ D * (L + 1) ^ D + 1) * 2 ^ (6 * (L + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hCact_le hK6)
          _ = 2 ^ (77 + (100 * 7 ^ D * (L + 1) ^ D + 1) + 6 * (L + 1)) := by
              rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc]
      have hexp : 77 + (100 * 7 ^ D * (L + 1) ^ D + 1) + 6 * (L + 1) ≤ C0 * (L + 1) ^ D - 1 := by
        have hC0 : 100 * 7 ^ D + 100 ≤ C0 := by dsimp only [C0]; omega
        have hmul := Nat.mul_le_mul_right ((L + 1) ^ D) hC0; rw [Nat.add_mul] at hmul; omega
      exact Nat.le_trans hprod (Nat.pow_le_pow_right (by decide) hexp)
    have ht_le : 2 ^ 77 * (((if gfn n ≤ 2 ^ n / (8 * n) then circuitCount n (gfn n) else 0) + 1) * K ^ 6) +
        ((k + 1) * (k * n + 5) + n + k + 10) + (gfn n).size ^ 2 ≤ 2 ^ (C0 * (L + 1) ^ D) := by
      have hpos : 1 ≤ C0 * (L + 1) ^ D := Nat.mul_pos (by dsimp only [C0]; omega) h1_D
      conv_rhs => rw [show C0 * (L + 1) ^ D = (C0 * (L + 1) ^ D - 1) + 1 by omega]
      rw [Nat.pow_succ]
      generalize 2 ^ 77 * (((if gfn n ≤ 2 ^ n / (8 * n) then circuitCount n (gfn n) else 0) + 1) * K ^ 6) = X at hmain ⊢
      omega
    have hs_le : 2 ^ 23 * K + ((k + 1) * n + k + 10) + 2 * (gfn n).size ≤ 2 ^ (C0 * (L + 1) ^ D) := by
      have h2 : (k + 1) * n + k + 10 ≤ (k + 1) * (k * n + 5) + n + k + 10 := by
        cases k with
        | zero => simp
        | succ k' =>
          have hkn : n ≤ (k' + 1) * n + 5 :=
            Nat.le_trans (Nat.le_mul_of_pos_left n (Nat.succ_pos k')) (Nat.le_add_right _ 5)
          have := Nat.mul_le_mul_left (k' + 1 + 1) hkn; omega
      have h3 : 2 * (gfn n).size ≤ (gfn n).size ^ 2 + 1 := by
        rcases Nat.lt_or_ge (gfn n).size 2 with hs | hs
        · rcases (by omega : (gfn n).size = 0 ∨ (gfn n).size = 1) with h0 | h0 <;> simp [h0]
        · have := Nat.mul_le_mul_right (gfn n).size hs; rw [Nat.pow_two]; omega
      have hK16 : K ≤ K ^ 6 := Nat.le_self_pow (by decide) K
      set Cact := if gfn n ≤ 2 ^ n / (8 * n) then circuitCount n (gfn n) else 0
      have hK_V : K ≤ (Cact + 1) * K ^ 6 := Nat.le_trans hK16 (Nat.le_mul_of_pos_left _ (by omega))
      have h1' : 2 ^ 23 * K + 1 ≤ 2 ^ 77 * ((Cact + 1) * K ^ 6) := by
        have h24 : 2 ^ 23 * K + 1 ≤ 2 ^ 24 * K := by rw [Nat.pow_succ]; omega
        calc 2 ^ 23 * K + 1 ≤ 2 ^ 24 * K := h24
          _ ≤ 2 ^ 24 * ((Cact + 1) * K ^ 6) := Nat.mul_le_mul_left _ hK_V
          _ ≤ 2 ^ 77 * ((Cact + 1) * K ^ 6) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))
      generalize 2 ^ 77 * ((Cact + 1) * K ^ 6) = X at ht_le h1'; omega
    exact ⟨hb.1, Nat.le_trans hb.2.1 ht_le, Nat.le_trans hb.2.2 hs_le⟩
  · let dS : Martingale := mkLogTruncSumMartingale (sizeB2Comp gfn) sizeB2Exp
      (sizeB2Comp_cons gfn) (sizeB2Comp_inact gfn)
    refine ⟨dS, ⟨sizeB2MartProg gProg, C0, D, fun w => ?_⟩, fun A hA => sizeB2Mart_succeeds gfn hevent hA⟩
    set L := Nat.log 2 (w.length + 2); set L0 := Nat.log 2 (w.length + 1); set K := w.length + 1
    have hL0_le : L0 ≤ L := Nat.log_mono_right (by omega)
    have hK_pow : K < 2 ^ (L + 1) := Nat.lt_of_lt_of_le (by omega : K < w.length + 2)
      (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) (w.length + 2)))
    have hL1_pos : 1 ≤ L + 1 := Nat.succ_pos L; have hL1_D : L + 1 ≤ (L + 1) ^ D := Nat.le_self_pow (by omega) (L + 1)
    have h1_D : 1 ≤ (L + 1) ^ D := Nat.one_le_pow _ _ hL1_pos; set Cmax := 2 ^ (100 * 7 ^ D * (L + 1) ^ D)
    set tgMax := (k + 1) * (k * L + 5) + L + k + 10; set sgMax := (k + 1) * L + k + 10; set gszMax := k * L + 1
    have hb := sizeB2MartProg_bounded gfn gProg
      (fun n => (k + 1) * (k * n + 5) + n + k + 10)
      (fun n => (k + 1) * n + k + 10) hgProg w Cmax tgMax sgMax gszMax
      (fun n hn _ _ => Nat.le_trans (hqpoly L n (by omega))
        (Nat.pow_le_pow_right (by decide) (by
          have := hR_le L; calc 100 * (L + 7) ^ D ≤ 100 * (7 ^ D * (L + 1) ^ D) := Nat.mul_le_mul_left 100 this
            _ = 100 * 7 ^ D * (L + 1) ^ D := (Nat.mul_assoc 100 (7 ^ D) _).symm)))
      (fun n hn => by
        dsimp only [tgMax]; have hnL : n ≤ L := by omega
        have h1 : k * n + 5 ≤ k * L + 5 := Nat.add_le_add_right (Nat.mul_le_mul_left k hnL) 5
        have h2 := Nat.mul_le_mul_left (k + 1) h1; omega)
      (fun n hn => by
        dsimp only [sgMax]; have hnL : n ≤ L := by omega
        have h1 := Nat.mul_le_mul_left (k + 1) hnL; omega)
      (fun n hn => by
        dsimp only [gszMax]; have hnL : n ≤ L := (by omega)
        have hknL : k * n ≤ k * L := Nat.mul_le_mul_left k hnL
        apply Nat.size_le.mpr
        calc n ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) k
          _ = 2 ^ (k * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
          _ < 2 ^ (k * L + 1) := Nat.pow_lt_pow_right (by decide) (by omega))
    have hCmax1 : Cmax + 1 ≤ 2 ^ (100 * 7 ^ D * (L + 1) ^ D + 1) := by
      have : 1 ≤ Cmax := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
    have hK5 : K ^ 5 ≤ 2 ^ (5 * (L + 1)) := by
      calc K ^ 5 ≤ (2 ^ (L + 1)) ^ 5 := Nat.pow_le_pow_left (Nat.le_of_lt hK_pow) 5
        _ = 2 ^ (5 * (L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hmain : 2 ^ 55 * ((Cmax + 1) * K ^ 5) ≤ 2 ^ (C0 * (L + 1) ^ D - 1) := by
      have hprod : 2 ^ 55 * ((Cmax + 1) * K ^ 5) ≤
          2 ^ (55 + (100 * 7 ^ D * (L + 1) ^ D + 1) + 5 * (L + 1)) := by
        calc _ ≤ 2 ^ 55 * (2 ^ (100 * 7 ^ D * (L + 1) ^ D + 1) * 2 ^ (5 * (L + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hCmax1 hK5)
          _ = 2 ^ (55 + (100 * 7 ^ D * (L + 1) ^ D + 1) + 5 * (L + 1)) := by
              rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc]
      have hexp : 55 + (100 * 7 ^ D * (L + 1) ^ D + 1) + 5 * (L + 1) ≤ C0 * (L + 1) ^ D - 1 := by
        have hC0 : 100 * 7 ^ D + 100 ≤ C0 := by dsimp only [C0]; omega
        have hmul := Nat.mul_le_mul_right ((L + 1) ^ D) hC0; rw [Nat.add_mul] at hmul; omega
      exact Nat.le_trans hprod (Nat.pow_le_pow_right (by decide) hexp)
    have haux : K * (tgMax + gszMax ^ 2) ≤ 2 ^ (C0 * (L + 1) ^ D - 1) := by
      have h1 : tgMax + gszMax ^ 2 ≤ 30 * (k + 1) ^ 2 * (L + 1) ^ 2 := by
        dsimp only [tgMax, gszMax]; have hkl : k * L ≤ (k + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
        have hbase : 1 ≤ (k + 1) * (L + 1) := Nat.mul_pos (by omega) hL1_pos
        have hsq : (k * L + 1) ^ 2 ≤ (2 * ((k + 1) * (L + 1))) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hsq' : (2 * ((k + 1) * (L + 1))) ^ 2 = 4 * (k + 1) ^ 2 * (L + 1) ^ 2 := by
          rw [Nat.mul_pow, Nat.mul_pow, show (2 : Nat) ^ 2 = 4 by decide, ← Nat.mul_assoc]
        have htg1 : (k + 1) * (k * L + 5) ≤ (k + 1) * (6 * ((k + 1) * (L + 1))) := Nat.mul_le_mul_left _ (by omega)
        have htg1' : (k + 1) * (6 * ((k + 1) * (L + 1))) ≤ 6 * (k + 1) ^ 2 * (L + 1) ^ 2 := by
          have : (L + 1) ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) _
          have hmul6 := Nat.mul_le_mul_left (6 * (k + 1) ^ 2) this
          calc (k + 1) * (6 * ((k + 1) * (L + 1)))
              = 6 * (k + 1) ^ 2 * (L + 1) := by rw [Nat.pow_two]; ac_rfl
            _ ≤ 6 * (k + 1) ^ 2 * (L + 1) ^ 2 := hmul6
        have hlk : L + k + 10 ≤ 12 * ((k + 1) ^ 2 * (L + 1) ^ 2) := by
          have hsq1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
          have hsq2 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ hL1_pos
          have hk2 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by decide) _
          have hl2 : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) _
          have h12 : 1 ≤ (k + 1) ^ 2 * (L + 1) ^ 2 := Nat.mul_pos hsq1 hsq2
          have hL2 : L + 1 ≤ (k + 1) ^ 2 * (L + 1) ^ 2 := Nat.le_trans hl2 (Nat.le_mul_of_pos_left _ hsq1)
          have hk2' : k + 1 ≤ (k + 1) ^ 2 * (L + 1) ^ 2 := Nat.le_trans hk2 (Nat.le_mul_of_pos_right _ hsq2); omega
        rw [Nat.mul_assoc 30, Nat.mul_assoc 6, Nat.mul_assoc 4] at *
        clear * - hsq hsq' htg1 htg1' hlk; omega
      have hL2_D : (L + 1) ^ 2 ≤ (L + 1) ^ D := Nat.pow_le_pow_right hL1_pos (by omega)
      have h2 : tgMax + gszMax ^ 2 ≤ 2 ^ (30 * (k + 1) ^ 2 * (L + 1) ^ D) :=
        Nat.le_trans (Nat.le_trans h1 (Nat.mul_le_mul_left _ hL2_D)) (Nat.le_of_lt Nat.lt_two_pow_self)
      have hprod : K * (tgMax + gszMax ^ 2) ≤ 2 ^ ((L + 1) + 30 * (k + 1) ^ 2 * (L + 1) ^ D) := by
        calc _ ≤ 2 ^ (L + 1) * 2 ^ (30 * (k + 1) ^ 2 * (L + 1) ^ D) := Nat.mul_le_mul (Nat.le_of_lt hK_pow) h2
          _ = 2 ^ ((L + 1) + 30 * (k + 1) ^ 2 * (L + 1) ^ D) := by rw [← Nat.pow_add]
      have hexp : (L + 1) + 30 * (k + 1) ^ 2 * (L + 1) ^ D ≤ C0 * (L + 1) ^ D - 1 := by
        have hC0 : 30 * (k + 1) ^ 2 + 2 ≤ C0 := by dsimp only [C0]; omega
        have hmul := Nat.mul_le_mul_right ((L + 1) ^ D) hC0; rw [Nat.add_mul] at hmul; omega
      exact Nat.le_trans hprod (Nat.pow_le_pow_right (by decide) hexp)
    have ht_le : 2 ^ 55 * ((Cmax + 1) * K ^ 5) + K * (tgMax + gszMax ^ 2) ≤ 2 ^ (C0 * (L + 1) ^ D) := by
      have hpos : 1 ≤ C0 * (L + 1) ^ D := Nat.mul_pos (by dsimp only [C0]; omega) h1_D
      conv_rhs => rw [show C0 * (L + 1) ^ D = (C0 * (L + 1) ^ D - 1) + 1 by omega]
      rw [Nat.pow_succ]; generalize 2 ^ 55 * ((Cmax + 1) * K ^ 5) = X at hmain ⊢; omega
    have hs_le : 2 ^ 19 * K + sgMax + 2 * gszMax ≤ 2 ^ (C0 * (L + 1) ^ D) := by
      have hK15 : K ≤ K ^ 5 := Nat.le_self_pow (by decide) K
      have hK_U : K ≤ (Cmax + 1) * K ^ 5 := Nat.le_trans hK15 (Nat.le_mul_of_pos_left _ (by omega))
      have h1 : 2 ^ 19 * K + 1 ≤ 2 ^ 55 * ((Cmax + 1) * K ^ 5) :=
        Nat.le_trans (by omega : 2 ^ 19 * K + 1 ≤ 2 ^ 20 * ((Cmax + 1) * K ^ 5))
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide)))
      have h2 : sgMax + 2 * gszMax ≤ K * (tgMax + gszMax ^ 2) + 1 := by
        have : sgMax + 2 * gszMax ≤ tgMax + gszMax ^ 2 + 1 := by
          dsimp only [sgMax, tgMax, gszMax]
          have h2g : 2 * (k * L + 1) ≤ (k * L + 1) ^ 2 + 1 := by
            have := Nat.mul_le_mul_left (k * L) (Nat.zero_le (k * L))
            have hsq : (k * L + 1) ^ 2 = (k * L) * (k * L) + 2 * (k * L) + 1 := by
              rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
            omega
          have hsg : (k + 1) * L ≤ (k + 1) * (k * L + 5) + L := by
            cases k with
            | zero => simp
            | succ k' =>
              have hL : L ≤ (k' + 1) * L + 5 :=
                Nat.le_trans (Nat.le_mul_of_pos_left L (Nat.succ_pos k')) (Nat.le_add_right _ 5)
              exact Nat.le_trans (Nat.mul_le_mul_left (k' + 1 + 1) hL) (Nat.le_add_right _ L)
          omega
        have h3 : tgMax + gszMax ^ 2 ≤ K * (tgMax + gszMax ^ 2) := Nat.le_mul_of_pos_left _ (by omega); omega
      generalize 2 ^ 55 * ((Cmax + 1) * K ^ 5) = X at ht_le h1; omega
    exact ⟨hb.1, Nat.le_trans hb.2.1 ht_le, Nat.le_trans hb.2.2 hs_le⟩

/-- **Flagship Theorem 2B-2 (`lutz90_subexp_circuits_pspace_meager_and_measure_zero`, Lutz 1990 Theorem 5.4):**
For every `c ≥ 8`, the class `SIZE_B2 (fun n => 2 ^ n / (c * n))` of languages admitting
subexponential `2 ^ n / (c * n)`-gate `B_2` circuits is both `pspace`-meager and `pspace`-measure
zero. Combined with `lutz90_espace_not_pspace_meager` and `lutz90_espace_not_pspace_measure_zero`,
almost every language in `ESPACE` requires `> 2 ^ n / (c * n)` `B_2` gates. -/
theorem lutz90_subexp_circuits_pspace_meager_and_measure_zero (c : Nat) (hc : 8 ≤ c) :
    IsMeager .pspace (SIZE_B2 (fun n => 2 ^ n / (c * n))) ∧
    IsMeasureZero .pspace (SIZE_B2 (fun n => 2 ^ n / (c * n))) := by
  set gfn : Nat → Nat := fun n => 2 ^ n / (c * n)
  set gProg : ResExpr := .div (.pow (.constNat 2) (.var 0)) (.mul (.constNat c) (.var 0))
  have hevent : ∃ N₁ : Nat, ∀ n ≥ N₁, gfn n ≤ 2 ^ n / (8 * n) :=
    ⟨1, fun n hn => Nat.div_le_div_left (Nat.mul_le_mul_right n hc) (by omega)⟩
  have hgProg : ∀ (n : Nat) (rest : List Val),
      Bounded gProg (Val.nat n :: rest) (.nat (gfn n))
        (64 * (c + 1 + 2 ^ n) ^ 2) (Val.envBitSize rest + 8 * (c + 1 + 2 ^ n)) := by
    intro n rest; let env := Val.nat n :: rest; set B := c + 1 + 2 ^ n; have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hB1 : 1 ≤ B := (by omega); have hB12 : B ≤ B * B := Nat.le_mul_of_pos_right B hB1
    have hsz2 := nat_size_2; have hn_le : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    have hsz_n : n.size ≤ B := Nat.le_trans (nat_size_le_self n) (by omega)
    have hsz_c : c.size ≤ B := Nat.le_trans (nat_size_le_self c) (by omega)
    have hsz_2n : (2 ^ n).size ≤ n + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
    have hsz_cn : (c * n).size ≤ c.size + n.size := by
      apply Nat.size_le.mpr
      rw [Nat.pow_add]; exact Nat.mul_lt_mul'' (Nat.lt_size_self c) (Nat.lt_size_self n)
    have hsz_div : (gfn n).size ≤ n + 1 := Nat.le_trans (nat_div_size_le (2 ^ n) _) hsz_2n
    have henv : Val.envBitSize env ≤ Val.envBitSize rest + B := by
      have : n.size + 1 ≤ B := by have := nat_size_le_self n; omega
      simp only [env, Val.envBitSize, Val.bitSize]; omega
    have hpowB : Bounded (.pow (.constNat 2) (.var 0)) env (.nat (2 ^ n)) (8 * (B * B))
        (Val.envBitSize rest + 4 * B) :=
      (Bounded.pow (Bounded.constNat 2 env) (Bounded.var (env := env) (k := 0) (v := .nat n) rfl)).mono
        (by have : (n + 1) * ((2 ^ n).size + 2) ≤ (1 * 3) * (B * B) :=
              mul_sq_coef 1 3 B (by clear * - hB1 hn_le; omega) (by clear * - hB1 hsz_2n hn_le; omega)
            simp only [Val.bitSize, hsz2]; omega) (by simp only [Val.bitSize, hsz2]; omega)
    have hmulB : Bounded (.mul (.constNat c) (.var 0)) env (.nat (c * n)) (16 * (B * B))
        (Val.envBitSize rest + 5 * B) :=
      (Bounded.mul (Bounded.constNat c env) (Bounded.var (env := env) (k := 0) (v := .nat n) rfl)).mono
        (by have hsq : (c.size + n.size + 2) ^ 2 ≤ 9 * (B * B) :=
              sq_coef_le 3 B (by have h2B : 2 ≤ B := by omega
                                 clear * - h2B hsz_c hsz_n; omega : _ ≤ 3 * B)
            have h16B : 16 ≤ B * B := Nat.mul_le_mul (by omega : 4 ≤ B) (by omega : 4 ≤ B)
            simp only [Val.bitSize]; omega) (by simp only [Val.bitSize]; omega)
    exact (Bounded.div hpowB hmulB).mono
      (by have hB2 : B ^ 2 = B * B := Nat.pow_two B
          have hsq : ((2 ^ n).size + (c * n).size + 2) ^ 2 ≤ 36 * (B * B) :=
            sq_coef_le 6 B (by clear * - hB1 hn_le hsz_2n hsz_cn hsz_c hsz_n; omega : _ ≤ 6 * B)
          have h16B : 16 ≤ B * B := Nat.mul_le_mul (by omega : 4 ≤ B) (by omega : 4 ≤ B)
          omega)
      (by have : (2 ^ n / (c * n)).size ≤ B :=
            Nat.le_trans (nat_div_size_le (2 ^ n) (c * n)) (by omega)
          omega)
  constructor
  · apply sizeB2_isMeager_of_inFamilyClass gfn .pspace hevent
    refine ⟨sizeB2AvoidProg gProg, 2 ^ 25 + 16 * (c + 1), 1, fun i w => ?_⟩
    have hb := sizeB2AvoidProg_bounded gfn gProg
      (fun n => 64 * (c + 1 + 2 ^ n) ^ 2) (fun n => 8 * (c + 1 + 2 ^ n)) hgProg i w
    dsimp only at hb; set n := (natToWord (i + w.length + 1)).length + 6; set K := i + w.length + 2
    have hls := linearSliceIndex_spec i w.length; have hp0_le := hls.2.2.1
    have hp_le : 2 ^ n ≤ 64 * K := by
      have : 2 ^ n = 32 * 2 ^ ((natToWord (i + w.length + 1)).length + 1) := by
        dsimp only [n]; rw [show (natToWord (i + w.length + 1)).length + 6 =
          ((natToWord (i + w.length + 1)).length + 1) + 5 by omega, Nat.pow_add,
          show (2 : Nat) ^ 5 = 32 by decide, Nat.mul_comm]
      omega
    have hgsz : (gfn n).size ≤ 64 * K := Nat.le_trans (nat_size_le_self _) (Nat.le_trans (Nat.div_le_self _ _) hp_le)
    refine ⟨hb.1, ?_⟩
    dsimp only [ResourceBound.Bounds]; have hK_le : K ≤ 2 * (i + w.length + 1) := (by omega); have hs := hb.2.2
    have hbd : 2 ^ 23 * K + 8 * (c + 1 + 2 ^ n) + 2 * (gfn n).size ≤
        (2 ^ 25 + 16 * (c + 1)) * (i + w.length + 1) ^ 1 := by
      rw [Nat.pow_one, Nat.add_mul]
      have hc1 : 8 * (c + 1) ≤ 16 * (c + 1) * (i + w.length + 1) :=
        Nat.le_trans (by omega : 8 * (c + 1) ≤ 16 * (c + 1)) (Nat.le_mul_of_pos_right _ (by omega))
      omega
    exact Nat.le_trans hs hbd
  · let dS : Martingale := mkLogTruncSumMartingale (sizeB2Comp gfn) sizeB2Exp
      (sizeB2Comp_cons gfn) (sizeB2Comp_inact gfn)
    refine ⟨dS, ⟨sizeB2MartProg gProg, 2 ^ 20 + 16 * (c + 1), 1, fun w => ?_⟩,
      fun A hA => sizeB2Mart_succeeds gfn hevent hA⟩
    set L := Nat.log 2 (w.length + 1); set K := w.length + 1; have h2L : 2 ^ L ≤ K := Nat.pow_log_le_self 2 (by omega)
    have hb := sizeB2MartProg_bounded gfn gProg
      (fun n => 64 * (c + 1 + 2 ^ n) ^ 2) (fun n => 8 * (c + 1 + 2 ^ n)) hgProg w
      (2 ^ K) (64 * (c + 1 + K) ^ 2) (8 * (c + 1 + K)) K
      (fun n hn hn6 hG => Nat.le_trans (circuitCount_le_two_pow_sub_quarter hn6 hG) (Nat.pow_le_pow_right (by decide)
          (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) h2L))))
      (fun n hn => by
        have : 2 ^ n ≤ K := Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) h2L
        exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 2))
      (fun n hn => by
        have : 2 ^ n ≤ K := Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) h2L; omega)
      (fun n hn => by
        have : 2 ^ n ≤ K := Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) h2L
        exact Nat.le_trans (nat_size_le_self _) (Nat.le_trans (Nat.div_le_self _ _) this))
    refine ⟨hb.1, ?_⟩
    dsimp only [ResourceBound.Bounds]
    have hbd : 2 ^ 19 * K + 8 * (c + 1 + K) + 2 * K ≤ (2 ^ 20 + 16 * (c + 1)) * K ^ 1 := by
      rw [Nat.pow_one, Nat.add_mul]
      have hc1 : 8 * (c + 1) ≤ 16 * (c + 1) * K :=
        Nat.le_trans (by omega : 8 * (c + 1) ≤ 16 * (c + 1)) (Nat.le_mul_of_pos_right _ (by omega))
      omega
    exact Nat.le_trans hb.2.2 hbd

/-- **Flagship Theorem 2B (`lutz90_small_circuits_meager_and_measure_zero`):**
Combined Lutz (1990) circuit-size abundance theorem:
1. For every fixed `k`, `SIZE_B2 (fun n => n ^ k)` is `p_2`-meager and `p_2`-measure zero (and
   hence strictly misses `EXP` in both category and measure).
2. For every `c ≥ 8`, `SIZE_B2 (fun n => 2 ^ n / (c * n))` is `pspace`-meager and `pspace`-measure
   zero (Lutz 1990 Theorem 5.4, and hence strictly misses `ESPACE` in both category and measure). -/
theorem lutz90_small_circuits_meager_and_measure_zero :
    (∀ k : Nat, IsMeager .p2 (SIZE_B2 (fun n => n ^ k)) ∧
      IsMeasureZero .p2 (SIZE_B2 (fun n => n ^ k)) ∧
      ∃ A : CantorSeq, InEXP A ∧ A ∉ SIZE_B2 (fun n => n ^ k)) ∧
    (∀ c : Nat, 8 ≤ c →
      IsMeager .pspace (SIZE_B2 (fun n => 2 ^ n / (c * n))) ∧
      IsMeasureZero .pspace (SIZE_B2 (fun n => 2 ^ n / (c * n))) ∧
      ∃ A : CantorSeq, InESPACE A ∧ A ∉ SIZE_B2 (fun n => 2 ^ n / (c * n))) := by
  refine ⟨fun k => ?_, fun c hc => ?_⟩
  · obtain ⟨hm, hμ⟩ := lutz90_poly_circuits_p2_meager_and_measure_zero k
    refine ⟨hm, hμ, ?_⟩
    by_contra h
    push Not at h
    exact lutz90_exp_not_p2_meager (isMeager_subset h hm)
  · obtain ⟨hm, hμ⟩ := lutz90_subexp_circuits_pspace_meager_and_measure_zero c hc
    refine ⟨hm, hμ, ?_⟩
    by_contra h
    push Not at h
    exact lutz90_espace_not_pspace_meager (isMeager_subset h hm)

end PNP.Lutz90CircuitAndOrthogonalityCore

