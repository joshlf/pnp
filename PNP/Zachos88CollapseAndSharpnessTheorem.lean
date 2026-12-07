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
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Zachos88SwappingAndAmplifyCore

/-!
# Zachos (1988) Flagship Theorems: `BPP ⊆ Σ_2^P ∩ Π_2^P`, `PH` Collapses, and Sharpness

This module establishes the main structural containment, polynomial-hierarchy collapse, and
sharpness theorems of Stathis Zachos, *"Probabilistic quantifiers and games"*,
*Journal of Computer and System Sciences* **36**(3):433–451 (June 1988,
`doi:10.1016/0022-0000(88)90037-2`).

## Contents

1. **Lautemann / Sipser–Gács Shift-Covering Counting Engine (`Section 1`):**
   - Exact finite counting lemmas over `Fin (2 ^ R)` and `Fin k → Fin (2 ^ R)`:
     `shift_cover_exists_of_small_error` (`2^R · ε^k < 1 ⇒ ∃` covering shift tuple) and
     `shift_cover_fails_of_small_yes` (`k · ε < 1 ⇒ ∀` shift tuples leave an uncovered coin),
     together with concrete parameter bounds `lautemann_param_ineqs` (`q = r₀ + 5`,
     `R = (12q + 1) r₀`, `k = 13 r₀ + 1`).
2. **Certified Shift-Disjunction and Shift-Conjunction Evaluators (`Section 2`):**
   - `anyShiftPred` (`∃ j < k, A(x, c ⊕ s_j)`) and `allShiftWitnessPred`
     (`∀ j < k, V(x, c ⊕ s_j, y_j)`), both proved concretely in `PClass` (`CorePolyTimeFn`).
3. **Flagship Theorem 3 — `BPP` Containment, `AM ⊆ Π_2^P`, and `PH` Collapses (`Section 3`):**
   - **`zachos_bpp_subset_sigma2_inter_pi2`:** `BPP ⊆ Σ_2^P ∩ Π_2^P`.
   - **`zachos_am_subset_pi2` & `zachos_coam_subset_sigma2`:** `AM ⊆ Π_2^P` and `co-AM ⊆ Σ_2^P`.
   - **`zachos_np_in_bpp_implies_ph_eq_bpp`:** `NP ⊆ BPP → PH = BPP`.
   - **`zachos_np_in_coam_implies_ph_eq_am`:** `NP ⊆ co-AM → PH = AM = co-AM = Σ_2^P = Π_2^P`.
4. **Flagship Theorem 4 — Unamplified Swap-Failure Sharpness & `decide` Witnesses (`Section 4`):**
   - **`unamplified_swap_fails_sharpness`:** Explicit `4 × 3` matrix `sharpMatrix4x3` (plus
     binary-coin `4 × 4` witness `sharpMatrix4x4`) where every row has acceptance fraction `1/3`
     (valid unamplified NO instance), yet swapping `∃` past `BP` yields acceptance fraction `1`
     (`100%` false-positive rate).
   - Kernel-checked `decide` witnesses for the `m = 2` amplified union bound (`4 · 1/16 = 1/4 ≤ 1/3`),
     the `4 × 3` unamplified counterexample, and 3-repetition majority amplification
     (`3/4 → 54/64 = 27/32 = 84.375%`).
-/

set_option autoImplicit false

namespace PNP.Zachos88CollapseAndSharpnessTheorem

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (CorePolyWitness CorePolyTimeFn core_id core_const core_consBit
  core_fst core_snd core_comp core_consBit_of core_fst_of core_snd_of core_pair core_append
  core_iteBool)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length core_loopN_bounded
  dropUnaryW dropUnaryW_eq core_dropUnaryW takeUnaryW takeUnaryW_eq core_takeUnaryW
  unaryLeW unaryLeW_eq core_unaryLeW)
open PNP.Zachos88ProbQuantifierCore
open PNP.Zachos88SwappingAndAmplifyCore

/-! ## Section 1: Lautemann / Sipser–Gács Shift-Covering Counting Engine -/

/-- Exact arithmetic inequalities for Lautemann / Sipser–Gács shift covering:
with `q = r₀ + 5`, `R = (12 * q + 1) * r₀`, and `k = 13 * r₀ + 1`,
both `R < k * q` and `k < 2 ^ q` hold for every `r₀ : Nat`. -/
theorem lautemann_param_ineqs (r0 : Nat) :
    let q := r0 + 5
    let R := (12 * q + 1) * r0
    let k := 13 * r0 + 1
    R < k * q ∧ k < 2 ^ q := by
  intro q R k
  constructor
  · dsimp only [R, k, q]
    have h1 : (12 * (r0 + 5) + 1) * r0 = 12 * r0 * (r0 + 5) + r0 := by ring
    have h2 : (13 * r0 + 1) * (r0 + 5) = 12 * r0 * (r0 + 5) + r0 * (r0 + 5) + (r0 + 5) := by ring
    rw [h1, h2]
    omega
  · dsimp only [k, q]
    have hpow : r0 < 2 ^ r0 := Nat.lt_two_pow_self
    have hadd : 2 ^ (r0 + 5) = 32 * 2 ^ r0 := by
      rw [Nat.pow_add]; ring
    rw [hadd]
    omega

/-- Counting lemma for shift tuples: the number of tuples `s : Fin k → Fin (2 ^ R)` such that
`∀ j, P (xorWords c (wordOfFin R (s j))) = false` equals `(acceptCount (!P) x R) ^ k`. -/
theorem card_bad_shifts_for_coin (P : Word → Word → Bool) (x : Word) (R k : Nat)
    (c : Fin (2 ^ R)) :
    (Finset.univ.filter (fun s : Fin k → Fin (2 ^ R) =>
      ∀ j : Fin k, P x (xorWords (wordOfFin R c) (wordOfFin R (s j))) = false)).card =
      (acceptCount (fun u w => !P u w) x R) ^ k := by
  let Bc : Finset (Fin (2 ^ R)) :=
    Finset.univ.filter (fun s0 : Fin (2 ^ R) =>
      P x (xorWords (wordOfFin R c) (wordOfFin R s0)) = false)
  have hBc_card : Bc.card = acceptCount (fun u w => !P u w) x R := by
    unfold acceptCount
    refine Finset.card_bij (fun s0 _ => xorFin R (wordOfFin R c) (wordOfFin_length R c) s0)
      ?_ ?_ ?_
    · intro s0 hs0
      simp only [Bc, Finset.mem_filter, Finset.mem_univ, true_and, wordOfFin_xorFin] at hs0 ⊢
      rw [xorWords_comm (wordOfFin R s0) (wordOfFin R c), hs0]; rfl
    · intro s1 _ s2 _ h
      exact (xorFin_involutive R (wordOfFin R c) (wordOfFin_length R c)).injective h
    · intro w hw
      refine ⟨xorFin R (wordOfFin R c) (wordOfFin_length R c) w, ?_,
        xorFin_involutive R (wordOfFin R c) (wordOfFin_length R c) w⟩
      simp only [Bc, Finset.mem_filter, Finset.mem_univ, true_and, wordOfFin_xorFin] at hw ⊢
      rw [xorWords_comm (wordOfFin R c), xorWords_right_cancel (by simp)]
      cases hP : P x (wordOfFin R w) with
      | false => rfl
      | true => rw [hP] at hw; cases hw
  have hpi :
      Finset.univ.filter (fun s : Fin k → Fin (2 ^ R) =>
        ∀ j : Fin k, P x (xorWords (wordOfFin R c) (wordOfFin R (s j))) = false) =
      Fintype.piFinset (fun _ : Fin k => Bc) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Bc]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hBc_card]

/-- **Lautemann / Sipser–Gács Shift-Covering Existence Lemma:**
If `acceptFrac P x R ≥ 1 - 1 / 2^q` and `R < k * q`, then there exists a `k`-tuple of length-`R`
XOR shifts covering the entire coin space `{0,1}^R`. -/
theorem shift_cover_exists_of_small_error (P : Word → Word → Bool) (x : Word) (R k q : Nat)
    (hgood : 1 - (1 : ℚ) / ((2 ^ q : Nat) : ℚ) ≤ acceptFrac P x R) (hlt : R < k * q) :
    ∃ s : Fin k → Word, (∀ j : Fin k, (s j).length = R) ∧
      ∀ c : Word, c.length = R → ∃ j : Fin k, P x (xorWords c (s j)) = true := by
  let Bad : Finset (Fin k → Fin (2 ^ R)) :=
    Finset.univ.biUnion (fun c : Fin (2 ^ R) =>
      Finset.univ.filter (fun s : Fin k → Fin (2 ^ R) =>
        ∀ j : Fin k, P x (xorWords (wordOfFin R c) (wordOfFin R (s j))) = false))
  have hbad_le : Bad.card ≤ 2 ^ R * (acceptCount (fun u w => !P u w) x R) ^ k := by
    calc
      Bad.card ≤ ∑ c : Fin (2 ^ R),
          (Finset.univ.filter (fun s : Fin k → Fin (2 ^ R) =>
            ∀ j : Fin k, P x (xorWords (wordOfFin R c) (wordOfFin R (s j))) = false)).card :=
        Finset.card_biUnion_le
      _ = ∑ _c : Fin (2 ^ R), (acceptCount (fun u w => !P u w) x R) ^ k := by
        congr 1; funext c; exact card_bad_shifts_for_coin P x R k c
      _ = 2 ^ R * (acceptCount (fun u w => !P u w) x R) ^ k := by simp
  have herr : acceptFrac (fun u w => !P u w) x R ≤ (1 : ℚ) / ((2 ^ q : Nat) : ℚ) := by
    rw [acceptFrac_not]; linarith
  have hbad_lt : Bad.card < (2 ^ R) ^ k := by
    have hrat : (Bad.card : ℚ) < ((2 ^ R) ^ k : ℚ) := by
      have hB_le : (Bad.card : ℚ) ≤ ((2 ^ R : Nat) : ℚ) *
          (acceptCount (fun u w => !P u w) x R : ℚ) ^ k := by
        exact_mod_cast hbad_le
      have h2Rpos : (0 : ℚ) < ((2 ^ R : Nat) : ℚ) := two_pow_rat_pos R
      have hcnt_le : (acceptCount (fun u w => !P u w) x R : ℚ) ≤
          ((2 ^ R : Nat) : ℚ) / ((2 ^ q : Nat) : ℚ) := by
        unfold acceptFrac at herr
        have := (div_le_iff₀ h2Rpos).mp herr
        linarith [show (1 : ℚ) / ((2 ^ q : Nat) : ℚ) * ((2 ^ R : Nat) : ℚ) =
          ((2 ^ R : Nat) : ℚ) / ((2 ^ q : Nat) : ℚ) by ring]
      have hpow_le : (acceptCount (fun u w => !P u w) x R : ℚ) ^ k ≤
          (((2 ^ R : Nat) : ℚ) / ((2 ^ q : Nat) : ℚ)) ^ k :=
        pow_le_pow_left₀ (by positivity) hcnt_le k
      have h2qpos : (0 : ℚ) < ((2 ^ q : Nat) : ℚ) ^ k := by positivity
      have hstrict : ((2 ^ R : Nat) : ℚ) < ((2 ^ q : Nat) : ℚ) ^ k := by
        have hnat : 2 ^ R < (2 ^ q) ^ k := by
          rw [← Nat.pow_mul, Nat.mul_comm]
          exact Nat.pow_lt_pow_right (by omega) hlt
        exact_mod_cast hnat
      have hdiv_lt : ((2 ^ R : Nat) : ℚ) / ((2 ^ q : Nat) : ℚ) ^ k < 1 :=
        (div_lt_one h2qpos).mpr hstrict
      have hmul_lt : ((2 ^ R : Nat) : ℚ) *
          (((2 ^ R : Nat) : ℚ) / ((2 ^ q : Nat) : ℚ)) ^ k < ((2 ^ R : Nat) : ℚ) ^ k := by
        rw [div_pow]
        have heq : ((2 ^ R : Nat) : ℚ) * (((2 ^ R : Nat) : ℚ) ^ k / ((2 ^ q : Nat) : ℚ) ^ k) =
            (((2 ^ R : Nat) : ℚ) / ((2 ^ q : Nat) : ℚ) ^ k) * ((2 ^ R : Nat) : ℚ) ^ k := by ring
        rw [heq]
        have hpos_k : (0 : ℚ) < ((2 ^ R : Nat) : ℚ) ^ k := by positivity
        nlinarith
      have hcast : (((2 ^ R : Nat) : ℚ) ^ k) = ((2 ^ R) ^ k : ℚ) := by push_cast; rfl
      calc
        (Bad.card : ℚ) ≤ ((2 ^ R : Nat) : ℚ) *
            (acceptCount (fun u w => !P u w) x R : ℚ) ^ k := hB_le
        _ ≤ ((2 ^ R : Nat) : ℚ) * (((2 ^ R : Nat) : ℚ) / ((2 ^ q : Nat) : ℚ)) ^ k :=
          mul_le_mul_of_nonneg_left hpow_le (le_of_lt h2Rpos)
        _ < ((2 ^ R : Nat) : ℚ) ^ k := hmul_lt
        _ = ((2 ^ R) ^ k : ℚ) := hcast
    exact_mod_cast hrat
  have hcard_univ : (Finset.univ : Finset (Fin k → Fin (2 ^ R))).card = (2 ^ R) ^ k := by
    simp [Fintype.card_pi]
  have hne : (Finset.univ \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (Finset.univ : Finset (Fin k → Fin (2 ^ R))) ⊆ Bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hle := Finset.card_le_card hsub
    rw [hcard_univ] at hle
    omega
  rcases hne with ⟨s, hs⟩
  rw [Finset.mem_sdiff] at hs
  refine ⟨fun j => wordOfFin R (s j), fun j => wordOfFin_length R (s j), fun c hc => ?_⟩
  let ic : Fin (2 ^ R) := finOfWord R c hc
  by_contra hnone
  push Not at hnone
  have hsbad : s ∈ Bad := by
    refine Finset.mem_biUnion.mpr ⟨ic, Finset.mem_univ ic, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    have hj := hnone j
    rw [wordOfFin_finOfWord]
    cases hP : P x (xorWords c (wordOfFin R (s j))) with
    | false => rfl
    | true => exact absurd hP hj
  exact hs.2 hsbad

/-- **Lautemann / Sipser–Gács Shift-Covering Failure Lemma:**
If `acceptFrac P x R ≤ 1 / 2^q` and `k < 2 ^ q`, then no `k`-tuple of length-`R` XOR shifts can
cover the coin space `{0,1}^R`. -/
theorem shift_cover_fails_of_small_yes (P : Word → Word → Bool) (x : Word) (R k q : Nat)
    (hsmall : acceptFrac P x R ≤ (1 : ℚ) / ((2 ^ q : Nat) : ℚ)) (hk : k < 2 ^ q)
    (s : Fin k → Word) (hs : ∀ j : Fin k, (s j).length = R) :
    ∃ c : Word, c.length = R ∧ ∀ j : Fin k, P x (xorWords c (s j)) = false := by
  let U : Word → Word → Bool := fun u c =>
    @decide (∃ j : Fin k, P u (xorWords c (s j)) = true) (Classical.propDecidable _)
  have hunion := acceptFrac_union_bound (ι := Fin k)
    (R := fun j u c => P u (xorWords c (s j))) (U := U) x R
    (fun c _ hUc => by
      simp only [U, decide_eq_true_eq] at hUc
      exact hUc)
  have hsum :
      (∑ j : Fin k, acceptFrac (fun u c => P u (xorWords c (s j))) x R) ≤
        (k : ℚ) * ((1 : ℚ) / ((2 ^ q : Nat) : ℚ)) := by
    calc
      _ = ∑ _j : Fin k, acceptFrac P x R := by
        congr 1; funext j; exact acceptFrac_xor_invariant P x (s j) R (hs j)
      _ = (k : ℚ) * acceptFrac P x R := by simp
      _ ≤ (k : ℚ) * ((1 : ℚ) / ((2 ^ q : Nat) : ℚ)) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
  have hlt1 : (k : ℚ) * ((1 : ℚ) / ((2 ^ q : Nat) : ℚ)) < 1 := by
    have hkQ : (k : ℚ) < ((2 ^ q : Nat) : ℚ) := by exact_mod_cast hk
    have hqpos : (0 : ℚ) < ((2 ^ q : Nat) : ℚ) := two_pow_rat_pos q
    rw [mul_one_div, div_lt_one hqpos]
    exact hkQ
  have hUlt : acceptFrac U x R < 1 := lt_of_le_of_lt (le_trans hunion hsum) hlt1
  by_contra hall
  push Not at hall
  have hall1 : acceptFrac U x R = 1 := by
    have h := acceptFrac_independent_of_coin (R := U) (x := x) (r := R) (b := true)
      (fun c hc => by
        simp only [U, decide_eq_true_eq]
        rcases hall c hc with ⟨j, hj⟩
        cases hP : P x (xorWords c (s j)) with
        | true => exact ⟨j, hP⟩
        | false => exact absurd hP hj)
    simpa using h
  linarith

/-! ## Section 2: Certified `CorePolyTimeFn` Shift-Disjunction and Shift-Conjunction Evaluators -/

private theorem repeat_succ_left_cs {α : Type} (f : α → α) :
    ∀ (n : Nat) (a : α), Nat.repeat f (n + 1) a = Nat.repeat f n (f a)
  | 0, _ => rfl
  | n + 1, a => congrArg f (repeat_succ_left_cs f n a)

/-- Checks whether `∃ j < k(|x|), A(x, c ⊕ s_j) = true` on `p = pairWord (pairWord x S) c`. -/
def anyShiftPred (A : Lang) (R k : PolyExpr) : Lang :=
  fun p =>
    let x := fstWord (fstWord p)
    let S := sndWord (fstWord p)
    let c := sndWord p
    decide (∃ j : Fin (k.eval x.length),
      A (pairWord x (xorWords c (sliceChunk S (R.eval x.length) j.val))) = true)

/-- Evaluation of `anyShiftPred` on paired input `pairWord (pairWord x S) c`. -/
@[simp]
theorem anyShiftPred_pair (A : Lang) (R k : PolyExpr) (x S c : Word) :
    anyShiftPred A R k (pairWord (pairWord x S) c) =
      decide (∃ j : Fin (k.eval x.length),
        A (pairWord x (xorWords c (sliceChunk S (R.eval x.length) j.val))) = true) := by
  unfold anyShiftPred
  dsimp only
  rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord]

private def anyShiftStep (A : Lang) (R k : PolyExpr) (st p : Word) : Word :=
  let idx := fstWord st
  let flag := sndWord st
  let x := fstWord (fstWord p)
  let bound := unaryWord (k.eval x.length)
  if unaryLeW bound idx then st
  else
    let S := sndWord (fstWord p)
    let c := sndWord p
    let sj := sliceChunk S (R.eval x.length) idx.length
    let hit := A (pairWord x (xorWords c sj))
    let flag' := if flag.headD false || hit then [true] else [false]
    pairWord (true :: idx) flag'

private theorem repeat_anyShiftStep (A : Lang) (R k : PolyExpr) (p : Word) :
    ∀ (n : Nat) (idx : Word) (b : Bool),
      idx.length + n ≤ k.eval (fstWord (fstWord p)).length →
      Nat.repeat (fun st => anyShiftStep A R k st p) n (pairWord idx [b]) =
        pairWord (List.replicate n true ++ idx)
          [b || decide (∃ j : Fin n,
            A (pairWord (fstWord (fstWord p))
              (xorWords (sndWord p)
                (sliceChunk (sndWord (fstWord p)) (R.eval (fstWord (fstWord p)).length)
                  (idx.length + j.val)))) = true)]
  | 0, idx, b, _ => by simp [Nat.repeat]
  | n + 1, idx, b, hle => by
      rw [repeat_succ_left_cs]
      let x := fstWord (fstWord p)
      have hnotle : unaryLeW (unaryWord (k.eval x.length)) idx = false := by
        rw [unaryLeW_eq, unaryWord_length, decide_eq_false_iff_not]
        dsimp only [x]; omega
      let hit0 := A (pairWord x (xorWords (sndWord p)
        (sliceChunk (sndWord (fstWord p)) (R.eval x.length) idx.length)))
      have h1 : anyShiftStep A R k (pairWord idx [b]) p =
          pairWord (true :: idx) [b || hit0] := by
        simp only [anyShiftStep, x, hit0, fstWord_pairWord, sndWord_pairWord, hnotle,
          Bool.false_eq_true, ↓reduceIte, List.headD_cons]
        cases b <;>
          cases A (pairWord (fstWord (fstWord p)) (xorWords (sndWord p)
            (sliceChunk (sndWord (fstWord p)) (R.eval (fstWord (fstWord p)).length)
              idx.length))) <;> rfl
      rw [h1, repeat_anyShiftStep A R k p n (true :: idx) (b || hit0) (by simp; omega)]
      have hidx : List.replicate n true ++ (true :: idx) = List.replicate (n + 1) true ++ idx := by
        rw [← List.singleton_append (x := true) (l := idx), ← List.append_assoc,
          ← List.replicate_succ', List.replicate_succ, List.cons_append]
      congr 1
      congr 1
      rw [Bool.or_assoc]
      congr 1
      cases h0 : hit0 with
      | true =>
          simp only [Bool.true_or]
          symm
          rw [decide_eq_true_eq]
          exact ⟨0, by simpa [hit0, x] using h0⟩
      | false =>
          simp only [Bool.false_or]
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨j, hj⟩
            refine ⟨j.succ, ?_⟩
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 j.val] using hj
          · rintro ⟨j, hj⟩
            refine Fin.cases ?_ ?_ j hj
            · intro hj0
              simp only [Fin.val_zero, Nat.add_zero] at hj0
              dsimp only [hit0, x] at h0
              rw [hj0] at h0; cases h0
            · intro j' hj'
              refine ⟨j', ?_⟩
              simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 j'.val] using hj'

/-- `anyShiftPred A R k` belongs to `PClass` whenever `A ∈ PClass`. -/
theorem anyShiftPred_in_pClass {A : Lang} (hA : PClass A) (R k : PolyExpr) :
    PClass (anyShiftPred A R k) := by
  let boundFn : Word → Word := fun p => unaryWord (k.eval (fstWord (fstWord p)).length)
  have hff : CorePolyTimeFn (fun p => fstWord (fstWord p)) := core_fst_of core_fst
  have hbound : CorePolyTimeFn boundFn :=
    @core_comp (fun p => fstWord (fstWord p)) (fun x => unaryWord (k.eval x.length))
      (core_polyExpr_unary k) hff
  have hstep : CorePolyTimeFn (fun q =>
      anyShiftStep A R k (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have hst := core_fst_of core_snd
    have hp := core_snd_of core_snd
    have hidx := core_fst_of hst
    have hflag := core_snd_of hst
    have hx := core_fst_of (core_fst_of hp)
    have hS := core_snd_of (core_fst_of hp)
    have hc := core_snd_of hp
    have hbd_q := core_comp hbound hp
    have hguard := core_unaryLeW hbd_q hidx
    have hR_q := core_comp (core_polyExpr_unary R) hx
    have hsj := core_sliceChunk hS hR_q hidx
    have hxor := core_xorWords hc hsj
    have hhit : CorePolyTimeFn (fun q =>
        [A (pairWord (fstWord (fstWord (sndWord (sndWord q))))
          (xorWords (sndWord (sndWord (sndWord q)))
            (sliceChunk (sndWord (fstWord (sndWord (sndWord q))))
              (R.eval (fstWord (fstWord (sndWord (sndWord q)))).length)
              (fstWord (fstWord (sndWord q))).length)))]) :=
      (core_comp hA (core_pair hx hxor)).of_eq fun _ => by simp only [unaryWord_length]
    have hflag' := core_iteBool (core_orBool (core_headDefFalse hflag) hhit)
      (core_const [true]) (core_const [false])
    exact (core_iteBool hguard hst (core_pair (core_consBit_of hidx true) hflag')).of_eq fun _ => by
      simp only [anyShiftStep, boundFn]
  rcases hbound with ⟨wb⟩
  have hloop := @core_loopN_bounded boundFn (fun _ => pairWord [] [false]) (anyShiftStep A R k)
    ⟨wb⟩ (core_const (pairWord [] [false])) hstep
    (fun p st => ∃ idx b, st = pairWord idx [b] ∧ idx.length ≤ (boundFn p).length)
    (2 * wb.coeff + 3) wb.deg
    (fun _ => ⟨[], false, rfl, Nat.zero_le _⟩)
    (fun p st hinv => by
      rcases hinv with ⟨idx, b, rfl, hidx_le⟩
      have h1 : 1 ≤ (p.length + 1) ^ wb.deg := Nat.pow_pos (Nat.succ_pos p.length)
      have hb_le := wb.len_le p
      have hbd : (pairWord idx [b]).length ≤ (2 * wb.coeff + 3) * (p.length + 1) ^ wb.deg := by
        rw [pairWord_length, List.length_singleton]
        calc
          2 * idx.length + 1 + 1
              ≤ 2 * (wb.coeff * (p.length + 1) ^ wb.deg) + 2 := by omega
          _ ≤ 2 * wb.coeff * (p.length + 1) ^ wb.deg + 3 * (p.length + 1) ^ wb.deg := by
              rw [Nat.mul_assoc]; omega
          _ = (2 * wb.coeff + 3) * (p.length + 1) ^ wb.deg := by ring
      refine ⟨hbd, ?_⟩
      by_cases hge : (boundFn p).length ≤ idx.length
      · have hleT : unaryLeW (unaryWord (k.eval (fstWord (fstWord p)).length)) idx = true := by
          rw [unaryLeW_eq, unaryWord_length, decide_eq_true_eq]
          simpa [boundFn, unaryWord_length] using hge
        exact ⟨idx, b, by
          simp only [anyShiftStep, fstWord_pairWord, hleT, ↓reduceIte], hidx_le⟩
      · have hleF : unaryLeW (unaryWord (k.eval (fstWord (fstWord p)).length)) idx = false := by
          rw [unaryLeW_eq, unaryWord_length, decide_eq_false_iff_not]
          simpa [boundFn, unaryWord_length] using hge
        let hit := A (pairWord (fstWord (fstWord p)) (xorWords (sndWord p)
          (sliceChunk (sndWord (fstWord p)) (R.eval (fstWord (fstWord p)).length) idx.length)))
        refine ⟨true :: idx, b || hit, ?_, by simp; omega⟩
        simp only [anyShiftStep, hit, fstWord_pairWord, sndWord_pairWord, hleF,
          Bool.false_eq_true, ↓reduceIte, List.headD_cons]
        cases b <;> cases A (pairWord (fstWord (fstWord p)) (xorWords (sndWord p)
          (sliceChunk (sndWord (fstWord p)) (R.eval (fstWord (fstWord p)).length) idx.length))) <;> rfl)
  exact (core_snd_of hloop).of_eq fun p => by
    have hrun := repeat_anyShiftStep A R k p (k.eval (fstWord (fstWord p)).length) [] false
      (by simp)
    simp only [boundFn, unaryWord_length, List.length_nil, Nat.zero_add, Bool.false_or] at hrun ⊢
    rw [hrun, sndWord_pairWord]
    rfl

/-- Checks whether `∀ j < k(|x|), V(pairWord (pairWord x (c ⊕ s_j)) y_j) = true`
on `p = pairWord (pairWord x S) (c ++ Y)` where `c` has length `R(|x|)` and `Y` has `k(|x|)`
witnesses of length `m(|x|)`. -/
def allShiftWitnessPred (V : Lang) (R k m : PolyExpr) : Lang :=
  fun p =>
    let x := fstWord (fstWord p)
    let S := sndWord (fstWord p)
    let cy := sndWord p
    let c := cy.take (R.eval x.length)
    let Y := cy.drop (R.eval x.length)
    decide (∀ j : Fin (k.eval x.length),
      V (pairWord (pairWord x (xorWords c (sliceChunk S (R.eval x.length) j.val)))
        (sliceChunk Y (m.eval x.length) j.val)) = true)

/-- Evaluation of `allShiftWitnessPred` on paired input `pairWord (pairWord x S) cy`. -/
@[simp]
theorem allShiftWitnessPred_pair (V : Lang) (R k m : PolyExpr) (x S cy : Word) :
    allShiftWitnessPred V R k m (pairWord (pairWord x S) cy) =
      decide (∀ j : Fin (k.eval x.length),
        V (pairWord (pairWord x (xorWords (cy.take (R.eval x.length))
            (sliceChunk S (R.eval x.length) j.val)))
          (sliceChunk (cy.drop (R.eval x.length)) (m.eval x.length) j.val)) = true) := by
  unfold allShiftWitnessPred
  dsimp only
  rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord]

private def allShiftWitnessStep (V : Lang) (R k m : PolyExpr) (st p : Word) : Word :=
  let idx := fstWord st
  let flag := sndWord st
  let x := fstWord (fstWord p)
  let bound := unaryWord (k.eval x.length)
  if unaryLeW bound idx then st
  else
    let S := sndWord (fstWord p)
    let cy := sndWord p
    let c := takeUnaryW (unaryWord (R.eval x.length)) cy
    let Y := dropUnaryW (unaryWord (R.eval x.length)) cy
    let sj := sliceChunk S (R.eval x.length) idx.length
    let yj := sliceChunk Y (m.eval x.length) idx.length
    let ok := V (pairWord (pairWord x (xorWords c sj)) yj)
    let flag' := if flag.headD false && ok then [true] else [false]
    pairWord (true :: idx) flag'

private theorem repeat_allShiftWitnessStep (V : Lang) (R k m : PolyExpr) (p : Word) :
    ∀ (n : Nat) (idx : Word) (b : Bool),
      idx.length + n ≤ k.eval (fstWord (fstWord p)).length →
      Nat.repeat (fun st => allShiftWitnessStep V R k m st p) n (pairWord idx [b]) =
        pairWord (List.replicate n true ++ idx)
          [b && decide (∀ j : Fin n,
            V (pairWord (pairWord (fstWord (fstWord p))
              (xorWords ((sndWord p).take (R.eval (fstWord (fstWord p)).length))
                (sliceChunk (sndWord (fstWord p)) (R.eval (fstWord (fstWord p)).length)
                  (idx.length + j.val))))
              (sliceChunk ((sndWord p).drop (R.eval (fstWord (fstWord p)).length))
                (m.eval (fstWord (fstWord p)).length) (idx.length + j.val))) = true)]
  | 0, idx, b, _ => by simp [Nat.repeat]
  | n + 1, idx, b, hle => by
      rw [repeat_succ_left_cs]
      let x := fstWord (fstWord p)
      have hnotle : unaryLeW (unaryWord (k.eval x.length)) idx = false := by
        rw [unaryLeW_eq, unaryWord_length, decide_eq_false_iff_not]
        dsimp only [x]; omega
      let ok0 := V (pairWord (pairWord x
        (xorWords ((sndWord p).take (R.eval x.length))
          (sliceChunk (sndWord (fstWord p)) (R.eval x.length) idx.length)))
        (sliceChunk ((sndWord p).drop (R.eval x.length)) (m.eval x.length) idx.length))
      have h1 : allShiftWitnessStep V R k m (pairWord idx [b]) p =
          pairWord (true :: idx) [b && ok0] := by
        simp only [allShiftWitnessStep, x, ok0, fstWord_pairWord, sndWord_pairWord, hnotle,
          Bool.false_eq_true, ↓reduceIte, List.headD_cons, takeUnaryW_eq, dropUnaryW_eq,
          unaryWord_length]
        cases b <;>
          cases V (pairWord (pairWord (fstWord (fstWord p))
            (xorWords ((sndWord p).take (R.eval (fstWord (fstWord p)).length))
              (sliceChunk (sndWord (fstWord p)) (R.eval (fstWord (fstWord p)).length) idx.length)))
            (sliceChunk ((sndWord p).drop (R.eval (fstWord (fstWord p)).length))
              (m.eval (fstWord (fstWord p)).length) idx.length)) <;> rfl
      rw [h1, repeat_allShiftWitnessStep V R k m p n (true :: idx) (b && ok0) (by simp; omega)]
      have hidx : List.replicate n true ++ (true :: idx) = List.replicate (n + 1) true ++ idx := by
        rw [← List.singleton_append (x := true) (l := idx), ← List.append_assoc,
          ← List.replicate_succ', List.replicate_succ, List.cons_append]
      congr 1
      congr 1
      rw [Bool.and_assoc]
      congr 1
      cases h0 : ok0 with
      | false =>
          simp only [Bool.false_and]
          symm
          rw [decide_eq_false_iff_not]
          intro hall
          have h0' := hall 0
          simp only [Fin.val_zero, Nat.add_zero] at h0'
          dsimp only [ok0, x] at h0
          rw [h0'] at h0; cases h0
      | true =>
          simp only [Bool.true_and]
          apply decide_eq_decide.mpr
          constructor
          · intro hall j
            refine Fin.cases ?_ ?_ j
            · simpa [ok0, x] using h0
            · intro j'
              simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 j'.val] using hall j'
          · intro hall j
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 j.val] using hall j.succ

/-- `allShiftWitnessPred V R k m` belongs to `PClass` whenever `V ∈ PClass`. -/
theorem allShiftWitnessPred_in_pClass {V : Lang} (hV : PClass V) (R k m : PolyExpr) :
    PClass (allShiftWitnessPred V R k m) := by
  let boundFn : Word → Word := fun p => unaryWord (k.eval (fstWord (fstWord p)).length)
  have hff : CorePolyTimeFn (fun p => fstWord (fstWord p)) := core_fst_of core_fst
  have hbound : CorePolyTimeFn boundFn :=
    @core_comp (fun p => fstWord (fstWord p)) (fun x => unaryWord (k.eval x.length))
      (core_polyExpr_unary k) hff
  have hstep : CorePolyTimeFn (fun q =>
      allShiftWitnessStep V R k m (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have hst := core_fst_of core_snd
    have hp := core_snd_of core_snd
    have hidx := core_fst_of hst
    have hflag := core_snd_of hst
    have hx := core_fst_of (core_fst_of hp)
    have hS := core_snd_of (core_fst_of hp)
    have hcy := core_snd_of hp
    have hbd_q := core_comp hbound hp
    have hguard := core_unaryLeW hbd_q hidx
    have hR_q := core_comp (core_polyExpr_unary R) hx
    have hm_q := core_comp (core_polyExpr_unary m) hx
    have hc := core_takeUnaryW hR_q hcy
    have hY := core_dropUnaryW hR_q hcy
    have hsj := core_sliceChunk hS hR_q hidx
    have hyj := core_sliceChunk hY hm_q hidx
    have hxor := core_xorWords hc hsj
    have hok : CorePolyTimeFn (fun q =>
        [V (pairWord (pairWord (fstWord (fstWord (sndWord (sndWord q))))
          (xorWords (takeUnaryW (unaryWord (R.eval (fstWord (fstWord (sndWord (sndWord q)))).length))
              (sndWord (sndWord (sndWord q))))
            (sliceChunk (sndWord (fstWord (sndWord (sndWord q))))
              (R.eval (fstWord (fstWord (sndWord (sndWord q)))).length)
              (fstWord (fstWord (sndWord q))).length)))
          (sliceChunk (dropUnaryW (unaryWord (R.eval (fstWord (fstWord (sndWord (sndWord q)))).length))
              (sndWord (sndWord (sndWord q))))
            (m.eval (fstWord (fstWord (sndWord (sndWord q)))).length)
            (fstWord (fstWord (sndWord q))).length))]) :=
      (core_comp hV (core_pair (core_pair hx hxor) hyj)).of_eq fun _ => by
        simp only [unaryWord_length]
    have hflag' := core_iteBool (core_andBool (core_headDefFalse hflag) hok)
      (core_const [true]) (core_const [false])
    exact (core_iteBool hguard hst (core_pair (core_consBit_of hidx true) hflag')).of_eq fun _ => by
      simp only [allShiftWitnessStep, boundFn]
  rcases hbound with ⟨wb⟩
  have hloop := @core_loopN_bounded boundFn (fun _ => pairWord [] [true])
    (allShiftWitnessStep V R k m)
    ⟨wb⟩ (core_const (pairWord [] [true])) hstep
    (fun p st => ∃ idx b, st = pairWord idx [b] ∧ idx.length ≤ (boundFn p).length)
    (2 * wb.coeff + 3) wb.deg
    (fun _ => ⟨[], true, rfl, Nat.zero_le _⟩)
    (fun p st hinv => by
      rcases hinv with ⟨idx, b, rfl, hidx_le⟩
      have h1 : 1 ≤ (p.length + 1) ^ wb.deg := Nat.pow_pos (Nat.succ_pos p.length)
      have hb_le := wb.len_le p
      have hbd : (pairWord idx [b]).length ≤ (2 * wb.coeff + 3) * (p.length + 1) ^ wb.deg := by
        rw [pairWord_length, List.length_singleton]
        calc
          2 * idx.length + 1 + 1
              ≤ 2 * (wb.coeff * (p.length + 1) ^ wb.deg) + 2 := by omega
          _ ≤ 2 * wb.coeff * (p.length + 1) ^ wb.deg + 3 * (p.length + 1) ^ wb.deg := by
              rw [Nat.mul_assoc]; omega
          _ = (2 * wb.coeff + 3) * (p.length + 1) ^ wb.deg := by ring
      refine ⟨hbd, ?_⟩
      by_cases hge : (boundFn p).length ≤ idx.length
      · have hleT : unaryLeW (unaryWord (k.eval (fstWord (fstWord p)).length)) idx = true := by
          rw [unaryLeW_eq, unaryWord_length, decide_eq_true_eq]
          simpa [boundFn, unaryWord_length] using hge
        exact ⟨idx, b, by
          simp only [allShiftWitnessStep, fstWord_pairWord, hleT, ↓reduceIte], hidx_le⟩
      · have hleF : unaryLeW (unaryWord (k.eval (fstWord (fstWord p)).length)) idx = false := by
          rw [unaryLeW_eq, unaryWord_length, decide_eq_false_iff_not]
          simpa [boundFn, unaryWord_length] using hge
        let ok := V (pairWord (pairWord (fstWord (fstWord p))
          (xorWords (takeUnaryW (unaryWord (R.eval (fstWord (fstWord p)).length)) (sndWord p))
            (sliceChunk (sndWord (fstWord p)) (R.eval (fstWord (fstWord p)).length) idx.length)))
          (sliceChunk (dropUnaryW (unaryWord (R.eval (fstWord (fstWord p)).length)) (sndWord p))
            (m.eval (fstWord (fstWord p)).length) idx.length))
        refine ⟨true :: idx, b && ok, ?_, by simp; omega⟩
        simp only [allShiftWitnessStep, ok, fstWord_pairWord, sndWord_pairWord, hleF,
          Bool.false_eq_true, ↓reduceIte, List.headD_cons]
        cases b <;>
          cases V (pairWord (pairWord (fstWord (fstWord p))
            (xorWords (takeUnaryW (unaryWord (R.eval (fstWord (fstWord p)).length)) (sndWord p))
              (sliceChunk (sndWord (fstWord p)) (R.eval (fstWord (fstWord p)).length) idx.length)))
            (sliceChunk (dropUnaryW (unaryWord (R.eval (fstWord (fstWord p)).length)) (sndWord p))
              (m.eval (fstWord (fstWord p)).length) idx.length)) <;> rfl)
  exact (core_snd_of hloop).of_eq fun p => by
    have hrun := repeat_allShiftWitnessStep V R k m p (k.eval (fstWord (fstWord p)).length) [] true
      (by simp)
    simp only [boundFn, unaryWord_length, List.length_nil, Nat.zero_add, Bool.true_and] at hrun ⊢
    rw [hrun, sndWord_pairWord]
    rfl

/-! ## Section 3: Flagship Theorem 3 — `BPP ⊆ Σ_2^P ∩ Π_2^P`, `AM ⊆ Π_2^P`, and `PH` Collapses -/

/-- **Lautemann / Sipser–Gács Inclusion (`BPP ⊆ Σ_2^P`):**
Every `BPP` language admits a concrete `∃ S ∀ c, ∃ j < k, A(x, c ⊕ s_j)` characterization
in `SigmaK 2`. -/
theorem zachos_bpp_subset_sigma2 {L : Lang} (hL : BPPClass L) : SigmaK 2 L := by
  rcases hL with ⟨r0, A0, hA0, hspec0⟩
  let qP : PolyExpr := .add r0 (.const 5)
  let uP : PolyExpr := .mul (.const 6) qP
  let R : PolyExpr := .mul (.add (.mul (.const 12) qP) (.const 1)) r0
  let kP : PolyExpr := .add (.mul (.const 13) r0) (.const 1)
  let A : Lang := oddMajLang A0 r0 uP
  have hA : PClass A := pClass_closedUnderPolyOddMaj r0 uP hA0
  let mS : PolyExpr := .mul kP R
  let F : Lang := fun z =>
    @decide (∀ c : Word, c.length = R.eval (fstWord z).length →
      anyShiftPred A R kP (pairWord z c) = true) (Classical.propDecidable _)
  have hF_in_pi1 : PiK 1 F := by
    let pullFn : Word → Word := fun p =>
      pairWord (fstWord p) (takeUnaryW (unaryWord (R.eval (fstWord (fstWord p)).length)) (sndWord p))
    have hpull : CorePolyTimeFn pullFn :=
      core_pair core_fst
        (core_takeUnaryW (core_comp (core_polyExpr_unary R) (core_fst_of core_fst)) core_snd)
    refine ⟨R, fun p => anyShiftPred A R kP (pullFn p),
      pClass_closedUnderPolyPullback (anyShiftPred_in_pClass hA R kP) hpull, fun z => ?_⟩
    simp only [F, decide_eq_true_eq]
    have hle : R.eval (fstWord z).length ≤ R.eval z.length := R.eval_mono (fstWord_length_le z)
    constructor
    · intro hall c' hc'
      simp only [pullFn, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length]
      exact hall (c'.take (R.eval (fstWord z).length))
        (by rw [List.length_take, hc', Nat.min_eq_left hle])
    · intro hall c hc
      have hmem := hall (c ++ List.replicate (R.eval z.length - R.eval (fstWord z).length) false)
        (by simp only [List.length_append, List.length_replicate, hc]; omega)
      simpa only [pullFn, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length,
        List.take_left' hc] using hmem
  refine ⟨mS, F, hF_in_pi1, fun x => ?_⟩
  have hamp_eq :
      acceptFrac (fun u c => A (pairWord u c)) x (R.eval x.length) =
      acceptFrac (oddMajPred (fun u c => A0 (pairWord u c)) (r0.eval x.length) (6 * qP.eval x.length))
        x ((12 * qP.eval x.length + 1) * r0.eval x.length) := by
    apply acceptFrac_congr
    intro c _
    simp [A, oddMajLang, uP, PolyExpr.eval, fstWord_pairWord, sndWord_pairWord]
  have ⟨hRlt, hklt⟩ := lautemann_param_ineqs (r0.eval x.length)
  have hR_eq : R.eval x.length = (12 * (r0.eval x.length + 5) + 1) * r0.eval x.length := by
    simp [R, qP, PolyExpr.eval]
  have hk_eq : kP.eval x.length = 13 * r0.eval x.length + 1 := by
    simp [kP, PolyExpr.eval]
  have hq_eq : qP.eval x.length = r0.eval x.length + 5 := by
    simp [qP, PolyExpr.eval]
  constructor
  · intro hLt
    have hgood : 1 - (1 : ℚ) / ((2 ^ (r0.eval x.length + 5) : Nat) : ℚ) ≤
        acceptFrac (fun u c => A (pairWord u c)) x (R.eval x.length) := by
      rw [hamp_eq, ← hq_eq]
      exact oddMaj_amplify_yes (qP.eval x.length) ((hspec0 x).1 hLt)
    rcases shift_cover_exists_of_small_error (fun u c => A (pairWord u c)) x
        (R.eval x.length) (kP.eval x.length) (r0.eval x.length + 5) hgood
        (by rw [hR_eq, hk_eq]; exact hRlt) with ⟨s, hslen, hcover⟩
    refine ⟨concatWords (kP.eval x.length) s,
      by rw [concatWords_length _ _ s hslen]; simp [mS, PolyExpr.eval], ?_⟩
    simp only [F, decide_eq_true_eq, fstWord_pairWord]
    intro c hc
    rw [anyShiftPred_pair, decide_eq_true_eq]
    rcases hcover c hc with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [sliceChunk_concatWords _ _ s hslen j]
    exact hj
  · rintro ⟨S, hSlen, hFS⟩
    simp only [F, decide_eq_true_eq, fstWord_pairWord] at hFS
    cases hLx : L x with
    | true => rfl
    | false =>
        exfalso
        have hsmall : acceptFrac (fun u c => A (pairWord u c)) x (R.eval x.length) ≤
            (1 : ℚ) / ((2 ^ (r0.eval x.length + 5) : Nat) : ℚ) := by
          rw [hamp_eq, ← hq_eq]
          exact oddMaj_amplify_no (qP.eval x.length) ((hspec0 x).2 hLx)
        let s : Fin (kP.eval x.length) → Word :=
          fun j => sliceChunk S (R.eval x.length) j.val
        have hslen : ∀ j : Fin (kP.eval x.length), (s j).length = R.eval x.length := by
          intro j
          apply sliceChunk_length
          rw [hSlen]
          simp only [mS, PolyExpr.eval]
          exact Nat.mul_le_mul_right _ j.isLt
        rcases shift_cover_fails_of_small_yes (fun u c => A (pairWord u c)) x
            (R.eval x.length) (kP.eval x.length) (r0.eval x.length + 5) hsmall
            (by rw [hk_eq]; exact hklt) s hslen with ⟨c, hclen, hbad⟩
        have hcov := hFS c hclen
        rw [anyShiftPred_pair, decide_eq_true_eq] at hcov
        rcases hcov with ⟨j, hj⟩
        have hf := hbad j
        simp only [s] at hf
        rw [hj] at hf; cases hf

/-- **Flagship Theorem 3a (`BPP ⊆ Σ_2^P ∩ Π_2^P`):**
Combining `zachos_bpp_subset_sigma2` with `co-BPP = BPP` and `Π_2^P = co-Σ_2^P`. -/
theorem zachos_bpp_subset_sigma2_inter_pi2 {L : Lang} (hL : BPPClass L) :
    SigmaK 2 L ∧ PiK 2 L :=
  ⟨zachos_bpp_subset_sigma2 hL,
   (piK_iff_compl_sigmaK 2 L).mpr (zachos_bpp_subset_sigma2 ((coBPP_eq_bpp L).mpr hL))⟩

/-- **Flagship Theorem 3b (`AM ⊆ Π_2^P`):**
Every Arthur–Merlin language lies in `Π_2^P = ∀·∃·P` via reverse Lautemann / Sipser–Gács
shift covering on amplified `AM = ∃⁺·NP`. -/
theorem zachos_am_subset_pi2 {L : Lang} (hL : AMClass L) : PiK 2 L := by
  rcases hL with ⟨r0, A0, hA0, hspec0⟩
  let qP : PolyExpr := .add r0 (.const 5)
  let uP : PolyExpr := .mul (.const 6) qP
  let R : PolyExpr := .mul (.add (.mul (.const 12) qP) (.const 1)) r0
  let kP : PolyExpr := .add (.mul (.const 13) r0) (.const 1)
  let A : Lang := oddMajLang A0 r0 uP
  have hA_np : NPClass A := npClass_closedUnderPolyOddMaj r0 uP hA0
  rcases hA_np with ⟨mA, V, hV, hAspec⟩
  let mW : PolyExpr := mA.comp (PolyExpr.pairLen R)
  let mS : PolyExpr := .mul kP R
  let mCY : PolyExpr := .add R (.mul kP mW)
  let E : Lang := fun z =>
    @decide (∃ cy : Word, cy.length = mCY.eval (fstWord z).length ∧
      allShiftWitnessPred V R kP mW (pairWord z cy) = true) (Classical.propDecidable _)
  have hE_in_np : SigmaK 1 E := by
    let pullFn : Word → Word := fun p =>
      pairWord (fstWord p) (takeUnaryW (unaryWord (mCY.eval (fstWord (fstWord p)).length)) (sndWord p))
    have hpull : CorePolyTimeFn pullFn :=
      core_pair core_fst
        (core_takeUnaryW (core_comp (core_polyExpr_unary mCY) (core_fst_of core_fst)) core_snd)
    refine ⟨mCY, fun p => allShiftWitnessPred V R kP mW (pullFn p),
      pClass_closedUnderPolyPullback (allShiftWitnessPred_in_pClass hV R kP mW) hpull, fun z => ?_⟩
    simp only [E, decide_eq_true_eq]
    have hle : mCY.eval (fstWord z).length ≤ mCY.eval z.length :=
      mCY.eval_mono (fstWord_length_le z)
    constructor
    · rintro ⟨cy, hcylen, hok⟩
      refine ⟨cy ++ List.replicate (mCY.eval z.length - mCY.eval (fstWord z).length) false,
        by simp only [List.length_append, List.length_replicate, hcylen]; omega, ?_⟩
      simp only [pullFn, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, unaryWord_length,
        List.take_left' hcylen]
      exact hok
    · rintro ⟨cy', hcy'len, hok⟩
      refine ⟨cy'.take (mCY.eval (fstWord z).length),
        by rw [List.length_take, hcy'len, Nat.min_eq_left hle], ?_⟩
      simpa only [pullFn, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq,
        unaryWord_length] using hok
  refine ⟨mS, E, hE_in_np, fun x => ?_⟩
  have hamp_eq :
      acceptFrac (fun u c => A (pairWord u c)) x (R.eval x.length) =
      acceptFrac (oddMajPred (fun u c => A0 (pairWord u c)) (r0.eval x.length) (6 * qP.eval x.length))
        x ((12 * qP.eval x.length + 1) * r0.eval x.length) := by
    apply acceptFrac_congr
    intro c _
    simp [A, oddMajLang, uP, PolyExpr.eval, fstWord_pairWord, sndWord_pairWord]
  have ⟨hRlt, hklt⟩ := lautemann_param_ineqs (r0.eval x.length)
  have hR_eq : R.eval x.length = (12 * (r0.eval x.length + 5) + 1) * r0.eval x.length := by
    simp [R, qP, PolyExpr.eval]
  have hk_eq : kP.eval x.length = 13 * r0.eval x.length + 1 := by
    simp [kP, PolyExpr.eval]
  have hq_eq : qP.eval x.length = r0.eval x.length + 5 := by
    simp [qP, PolyExpr.eval]
  constructor
  · intro hLt S hSlen
    simp only [E, decide_eq_true_eq, fstWord_pairWord]
    have hgood : 1 - (1 : ℚ) / ((2 ^ (r0.eval x.length + 5) : Nat) : ℚ) ≤
        acceptFrac (fun u c => A (pairWord u c)) x (R.eval x.length) := by
      rw [hamp_eq, ← hq_eq]
      exact oddMaj_amplify_yes (qP.eval x.length) ((hspec0 x).1 hLt)
    have hsmall_not : acceptFrac (fun u c => !A (pairWord u c)) x (R.eval x.length) ≤
        (1 : ℚ) / ((2 ^ (r0.eval x.length + 5) : Nat) : ℚ) := by
      rw [acceptFrac_not]; linarith
    let s : Fin (kP.eval x.length) → Word := fun j => sliceChunk S (R.eval x.length) j.val
    have hslen : ∀ j : Fin (kP.eval x.length), (s j).length = R.eval x.length := by
      intro j
      apply sliceChunk_length
      rw [hSlen]; simp only [mS, PolyExpr.eval]
      exact Nat.mul_le_mul_right _ j.isLt
    rcases shift_cover_fails_of_small_yes (fun u c => !A (pairWord u c)) x
        (R.eval x.length) (kP.eval x.length) (r0.eval x.length + 5) hsmall_not
        (by rw [hk_eq]; exact hklt) s hslen with ⟨c, hclen, hall_true⟩
    have hex_y : ∀ j : Fin (kP.eval x.length), ∃ y : Word, y.length = mW.eval x.length ∧
        V (pairWord (pairWord x (xorWords c (s j))) y) = true := by
      intro j
      have hAj : A (pairWord x (xorWords c (s j))) = true := by
        have hf := hall_true j
        cases hval : A (pairWord x (xorWords c (s j))) with
        | true => rfl
        | false => rw [hval] at hf; cases hf
      rcases (hAspec _).mp hAj with ⟨y, hylen, hVy⟩
      have hylen' : y.length = mW.eval x.length := by
        have hxor_len : (xorWords c (s j)).length = R.eval x.length := by
          rw [xorWords_length, hclen, hslen j, min_self]
        simpa only [mW, PolyExpr.eval_comp, PolyExpr.eval_pairLen, pairWord_length, hxor_len]
          using hylen
      exact ⟨y, hylen', hVy⟩
    choose fY hfYlen hfYgood using hex_y
    let Y := concatWords (kP.eval x.length) fY
    have hYlen : Y.length = kP.eval x.length * mW.eval x.length :=
      concatWords_length _ _ fY hfYlen
    refine ⟨c ++ Y, by simp only [mCY, PolyExpr.eval, List.length_append, hclen, hYlen], ?_⟩
    rw [allShiftWitnessPred_pair, decide_eq_true_eq]
    intro j
    rw [List.take_left' hclen, List.drop_left' hclen,
      sliceChunk_concatWords _ _ fY hfYlen j]
    exact hfYgood j
  · intro hall
    cases hLx : L x with
    | true => rfl
    | false =>
        exfalso
        have hsmall : acceptFrac (fun u c => A (pairWord u c)) x (R.eval x.length) ≤
            (1 : ℚ) / ((2 ^ (r0.eval x.length + 5) : Nat) : ℚ) := by
          rw [hamp_eq, ← hq_eq]
          exact oddMaj_amplify_no (qP.eval x.length) ((hspec0 x).2 hLx)
        have hgood_not : 1 - (1 : ℚ) / ((2 ^ (r0.eval x.length + 5) : Nat) : ℚ) ≤
            acceptFrac (fun u c => !A (pairWord u c)) x (R.eval x.length) := by
          rw [acceptFrac_not]; linarith
        rcases shift_cover_exists_of_small_error (fun u c => !A (pairWord u c)) x
            (R.eval x.length) (kP.eval x.length) (r0.eval x.length + 5) hgood_not
            (by rw [hR_eq, hk_eq]; exact hRlt) with ⟨s, hslen, hcover⟩
        let S := concatWords (kP.eval x.length) s
        have hSlen : S.length = mS.eval x.length := by
          rw [concatWords_length _ _ s hslen]; simp [mS, PolyExpr.eval]
        have hES := hall S hSlen
        simp only [E, decide_eq_true_eq, fstWord_pairWord] at hES
        rcases hES with ⟨cy, hcylen, hallV⟩
        rw [allShiftWitnessPred_pair, decide_eq_true_eq] at hallV
        let c := cy.take (R.eval x.length)
        have hclen : c.length = R.eval x.length := by
          rw [List.length_take, hcylen]
          exact Nat.min_eq_left (by simp only [mCY, PolyExpr.eval]; omega)
        rcases hcover c hclen with ⟨j, hj⟩
        have hVj := hallV j
        rw [sliceChunk_concatWords _ _ s hslen j] at hVj
        have hyl : (sliceChunk (cy.drop (R.eval x.length)) (mW.eval x.length) j.val).length =
            mA.eval (pairWord x (xorWords c (s j))).length := by
          have hslice : (sliceChunk (cy.drop (R.eval x.length)) (mW.eval x.length) j.val).length =
              mW.eval x.length := by
            apply sliceChunk_length
            rw [List.length_drop, hcylen]
            have hsub : mCY.eval x.length - R.eval x.length =
                kP.eval x.length * mW.eval x.length := by
              simp only [mCY, PolyExpr.eval]; omega
            rw [hsub]
            exact Nat.mul_le_mul_right _ j.isLt
          have hxor_len : (xorWords c (s j)).length = R.eval x.length := by
            rw [xorWords_length, hclen, hslen j, min_self]
          rw [hslice]
          simp only [mW, PolyExpr.eval_comp, PolyExpr.eval_pairLen, pairWord_length, hxor_len]
        have hAj : A (pairWord x (xorWords c (s j))) = true :=
          (hAspec _).mpr ⟨_, hyl, hVj⟩
        rw [hAj] at hj; cases hj

/-- Dual inclusion: `co-AM ⊆ Σ_2^P`. -/
theorem zachos_coam_subset_sigma2 {L : Lang} (hL : CoAMClass L) : SigmaK 2 L := by
  have hpi : PiK 2 (fun x => !L x) := zachos_am_subset_pi2 hL
  have hcs := (piK_iff_compl_sigmaK 2 (fun x => !L x)).mp hpi
  change SigmaK 2 (fun x => !(!L x)) at hcs
  simpa only [Bool.not_not] using hcs

/-- **Flagship Theorem 3c (`NP ⊆ BPP → PH = BPP`):**
If `NP ⊆ BPP`, then the entire polynomial-time hierarchy collapses to `BPP`. -/
theorem zachos_np_in_bpp_implies_ph_eq_bpp
    (hNP : ∀ L : Lang, NPClass L → BPPClass L) :
    ∀ L : Lang, PHClass L ↔ BPPClass L := by
  have hlevel : ∀ k : Nat, ∀ L : Lang, SigmaK k L → BPPClass L := by
    intro k
    induction k with
    | zero => exact fun _ hL => pClass_subset_bpp hL
    | succ k ih =>
        intro L hL
        have hpi_bpp : ∀ A : Lang, PiK k A → BPPClass A := fun A hA =>
          (coBPP_eq_bpp A).mp (ih _ ((piK_iff_compl_sigmaK k A).mp hA))
        have hMA : MAClass L := existsOp_mono hpi_bpp hL
        have hAM : AMClass L := zachos_ma_subset_am hMA
        have hBP_BPP : BPOp BPPClass L := bpOp_mono hNP hAM
        exact (zachos_bp_idempotent pClass_closedUnderPolyPullback
          pClass_closedUnderPolyOddMaj L).mp hBP_BPP
  intro L
  constructor
  · rintro ⟨k, hk⟩
    exact hlevel k L hk
  · intro hBPP
    exact ⟨2, zachos_bpp_subset_sigma2 hBPP⟩

/-- **Flagship Theorem 3d (`NP ⊆ co-AM → PH = AM = co-AM = Σ_2^P = Π_2^P`):**
If `NP ⊆ co-AM` (equivalently `co-NP ⊆ AM`), then the entire polynomial-time hierarchy collapses
to `AM = co-AM = Σ_2^P = Π_2^P`. -/
theorem zachos_np_in_coam_implies_ph_eq_am
    (hNP : ∀ L : Lang, NPClass L → CoAMClass L) :
    (∀ L : Lang, PHClass L ↔ AMClass L) ∧
    (∀ L : Lang, AMClass L ↔ CoAMClass L) ∧
    (∀ L : Lang, SigmaK 2 L ↔ AMClass L) ∧
    (∀ L : Lang, PiK 2 L ↔ AMClass L) := by
  have hCoNP_AM : ∀ L : Lang, CoNPClass L → AMClass L := by
    intro L hL
    have h1 : CoAMClass (fun x => !L x) := hNP (fun x => !L x) hL
    change AMClass (fun x => !(!L x)) at h1
    simpa only [Bool.not_not] using h1
  have hS2_AM : ∀ L : Lang, SigmaK 2 L → AMClass L := by
    intro L hL
    have hExCoNP : ExistsOp CoNPClass L := (sigmaK_two_iff_exists_coNP L).mp hL
    have hExAM : ExistsOp AMClass L := existsOp_mono hCoNP_AM hExCoNP
    exact zachos_exists_am_subset_am hExAM
  have hS2_P2 : ∀ L : Lang, SigmaK 2 L → PiK 2 L :=
    fun L hL => zachos_am_subset_pi2 (hS2_AM L hL)
  have hP2_S2 : ∀ L : Lang, PiK 2 L → SigmaK 2 L := by
    intro L hL
    have hcs : SigmaK 2 (fun x => !L x) := (piK_iff_compl_sigmaK 2 L).mp hL
    have hp2 : PiK 2 (fun x => !L x) := hS2_P2 _ hcs
    have hcs2 := (piK_iff_compl_sigmaK 2 _).mp hp2
    change SigmaK 2 (fun x => !(!L x)) at hcs2
    simpa only [Bool.not_not] using hcs2
  have hAM_S2 : ∀ L : Lang, AMClass L → SigmaK 2 L :=
    fun L hL => hP2_S2 L (zachos_am_subset_pi2 hL)
  have hAM_coAM : ∀ L : Lang, AMClass L ↔ CoAMClass L := by
    intro L
    constructor
    · intro hL
      have hP2 : PiK 2 L := zachos_am_subset_pi2 hL
      have hS2c : SigmaK 2 (fun x => !L x) := (piK_iff_compl_sigmaK 2 L).mp hP2
      exact hS2_AM _ hS2c
    · intro hL
      exact hS2_AM L (zachos_coam_subset_sigma2 hL)
  have hSigma_collapse : ∀ k : Nat, ∀ L : Lang, SigmaK k L → SigmaK 2 L := by
    intro k
    induction k with
    | zero => exact fun L hL => sigmaK_mono (by omega : 0 ≤ 2) hL
    | succ k ih =>
        intro L hL
        have hPi_S2 : ∀ A : Lang, PiK k A → SigmaK 2 A := fun A hA =>
          hP2_S2 A ((piK_iff_compl_sigmaK 2 A).mpr (ih _ ((piK_iff_compl_sigmaK k A).mp hA)))
        have hExS2 : ExistsOp (SigmaK 2) L := existsOp_mono hPi_S2 hL
        have hExExCoNP : ExistsOp (ExistsOp CoNPClass) L :=
          existsOp_mono (fun A hA => (sigmaK_two_iff_exists_coNP A).mp hA) hExS2
        exact (sigmaK_two_iff_exists_coNP L).mpr
          (zachos_exists_exists coNPClass_closedUnderPolyPullback hExExCoNP)
  refine ⟨fun L => ⟨fun ⟨k, hk⟩ => hS2_AM L (hSigma_collapse k L hk),
      fun hAM => ⟨2, hAM_S2 L hAM⟩⟩,
    hAM_coAM,
    fun L => ⟨hS2_AM L, hAM_S2 L⟩,
    fun L => ⟨fun hP2 => hS2_AM L (hP2_S2 L hP2), zachos_am_subset_pi2⟩⟩

/-! ## Section 4: Flagship Theorem 4 — Sharpness Counterexamples & Kernel-Checked `decide` Witnesses -/

/-- Explicit `4 × 3` Boolean matrix witnessing that swapping `∃` past unamplified `BP` (`1/3`
error) fails catastrophically: every row `y ∈ Fin 4` has exactly `1/3` acceptance, yet
`∃ y, sharpMatrix4x3 y r` accepts on all `3/3` coins (`100%` false-positive rate). -/
def sharpMatrix4x3 : Fin 4 → Fin 3 → Bool
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨1, _⟩, ⟨1, _⟩ => true
  | ⟨2, _⟩, ⟨2, _⟩ => true
  | ⟨3, _⟩, ⟨0, _⟩ => true
  | _, _ => false

/-- **Flagship Theorem 4a (Unamplified `4 × 3` Swap-Failure Sharpness):**
In `sharpMatrix4x3`, every witness row `y ∈ Fin 4` has acceptance fraction exactly `1/3` (a valid
unamplified `BP` NO instance), yet the swapped existential disjunction `∃ y, sharpMatrix4x3 y r`
has acceptance fraction `1` (`3/3`), strictly exceeding `1/3` and proving amplification below
`2^{-m}` is strictly necessary for Zachos's Swapping Lemma. -/
theorem unamplified_swap_fails_sharpness :
    (∀ y : Fin 4,
      ((Finset.univ.filter (fun r : Fin 3 => sharpMatrix4x3 y r = true)).card : ℚ) / 3 =
        (1 : ℚ) / 3) ∧
    ((Finset.univ.filter (fun r : Fin 3 => ∃ y : Fin 4, sharpMatrix4x3 y r = true)).card : ℚ) / 3 =
      1 ∧
    ¬ (((Finset.univ.filter (fun r : Fin 3 => ∃ y : Fin 4, sharpMatrix4x3 y r = true)).card : ℚ) /
        3 ≤ (1 : ℚ) / 3) := by
  have hrows : ∀ y : Fin 4,
      (Finset.univ.filter (fun r : Fin 3 => sharpMatrix4x3 y r = true)).card = 1 := by
    decide
  have hcol :
      (Finset.univ.filter (fun r : Fin 3 => ∃ y : Fin 4, sharpMatrix4x3 y r = true)).card = 3 := by
    decide
  refine ⟨fun y => by rw [hrows y]; norm_num, by rw [hcol]; norm_num, by rw [hcol]; norm_num⟩

/-- Binary-coin (`m = 2`, `r = 2`, `4 × 4` identity) companion sharpness witness:
every length-`2` witness `y` has `acceptFrac = 1/4 ≤ 1/3`, yet `∃ y, y = c` has `acceptFrac = 1`. -/
def sharpBinaryPred : Word → Word → Word → Bool :=
  fun _ y c => y == c

/-- Binary-coin (`Fin (2 ^ 2)`) swap-failure sharpness: each of the `4` length-`2` witnesses has
`acceptFrac = 1/4 ≤ 1/3`, yet after swapping `∃` past `BP` the acceptance fraction jumps to `1`. -/
theorem unamplified_binary_swap_fails_sharpness (x : Word) :
    (∀ y : Word, y.length = 2 →
      acceptFrac (fun u c => sharpBinaryPred u y c) x 2 = (1 : ℚ) / 4 ∧
      acceptFrac (fun u c => sharpBinaryPred u y c) x 2 ≤ (1 : ℚ) / 3) ∧
    acceptFrac (fun u c =>
      @decide (∃ y : Word, y.length = 2 ∧ sharpBinaryPred u y c = true)
        (Classical.propDecidable _)) x 2 = 1 := by
  constructor
  · intro y hy
    have hcnt : acceptCount (fun u c => sharpBinaryPred u y c) x 2 = 1 := by
      unfold acceptCount sharpBinaryPred
      have hfilt :
          Finset.univ.filter (fun i : Fin (2 ^ 2) => (y == wordOfFin 2 i) = true) =
            {finOfWord 2 y hy} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, beq_iff_eq]
        constructor
        · intro heq
          apply wordOfFin_injective 2
          rw [wordOfFin_finOfWord, heq]
        · intro hi
          rw [hi, wordOfFin_finOfWord]
      rw [hfilt, Finset.card_singleton]
    have hfrac : acceptFrac (fun u c => sharpBinaryPred u y c) x 2 = (1 : ℚ) / 4 := by
      unfold acceptFrac
      rw [hcnt]
      norm_num
    exact ⟨hfrac, by rw [hfrac]; norm_num⟩
  · have h := acceptFrac_independent_of_coin
      (R := fun u c => @decide (∃ y : Word, y.length = 2 ∧ sharpBinaryPred u y c = true)
        (Classical.propDecidable _))
      (x := x) (r := 2) (b := true)
      (fun c hc => by
        simp only [decide_eq_true_eq]
        exact ⟨c, hc, by simp [sharpBinaryPred]⟩)
    simpa using h

/-- Concrete `m = 2`, `r = 4` (`4 × 16`) amplified witness matrix: row `y ∈ Fin 4` accepts only
on coin `y.val ∈ Fin 16` (`1/16` per row), so the swapped union accepts on exactly `4/16 = 1/4`. -/
def amplifiedMatrix4x16 (y : Fin 4) (c : Fin 16) : Bool :=
  y.val == c.val

/-- Concrete `r = 2` (`Fin 4`) predicate accepting `3/4` of coins (`i.val ≠ 0`), witnessing
exact 3-repetition majority amplification `3/4 → 54/64 = 27/32 = 84.375%`. -/
def threeQuartersPred (_ : Word) (c : Word) : Bool :=
  decide (c ≠ [false, false])

/-- **Flagship Theorem 4b (Kernel-Checked `decide` Witnesses):**
1. Exact `m = 2` (`4` witnesses) amplified union bound (`4 · 1/16 = 1/4 ≤ 1/3`) and concrete
   `4 × 16` matrix witness (`1` hit per row, `4` total union hits).
2. Exact unamplified `4 × 3` counterexample counts (`1` hit per row vs `3` union hits).
3. Exact 3-repetition majority amplification on `p = 3/4` (`acceptCount = 3` on `2`-bit coins,
   `oddMajPred` `acceptCount = 54` on `6`-bit coins, giving `54/64 = 27/32 = 84.375%`). -/
theorem zachos88_kernel_decide_witnesses :
    ((4 : ℚ) * ((1 : ℚ) / 16) = (1 : ℚ) / 4 ∧ (1 : ℚ) / 4 ≤ (1 : ℚ) / 3) ∧
    (∀ y : Fin 4,
      (Finset.univ.filter (fun c : Fin 16 => amplifiedMatrix4x16 y c = true)).card = 1) ∧
    (Finset.univ.filter (fun c : Fin 16 => ∃ y : Fin 4, amplifiedMatrix4x16 y c = true)).card = 4 ∧
    (∀ y : Fin 4,
      (Finset.univ.filter (fun r : Fin 3 => sharpMatrix4x3 y r = true)).card = 1) ∧
    (Finset.univ.filter (fun r : Fin 3 => ∃ y : Fin 4, sharpMatrix4x3 y r = true)).card = 3 ∧
    acceptCount threeQuartersPred [] 2 = 3 ∧
    acceptCount (oddMajPred threeQuartersPred 2 1) [] 6 = 54 ∧
    acceptFrac threeQuartersPred [] 2 = (3 : ℚ) / 4 ∧
    acceptFrac (oddMajPred threeQuartersPred 2 1) [] 6 = (27 : ℚ) / 32 := by
  have h1 : (4 : ℚ) * ((1 : ℚ) / 16) = (1 : ℚ) / 4 ∧ (1 : ℚ) / 4 ≤ (1 : ℚ) / 3 := by norm_num
  have h2 : ∀ y : Fin 4,
      (Finset.univ.filter (fun c : Fin 16 => amplifiedMatrix4x16 y c = true)).card = 1 := by decide
  have h3 :
      (Finset.univ.filter (fun c : Fin 16 => ∃ y : Fin 4, amplifiedMatrix4x16 y c = true)).card =
        4 := by decide
  have h4 : ∀ y : Fin 4,
      (Finset.univ.filter (fun r : Fin 3 => sharpMatrix4x3 y r = true)).card = 1 := by decide
  have h5 :
      (Finset.univ.filter (fun r : Fin 3 => ∃ y : Fin 4, sharpMatrix4x3 y r = true)).card = 3 := by
    decide
  have h6 : acceptCount threeQuartersPred [] 2 = 3 := by decide
  have h7 : acceptCount (oddMajPred threeQuartersPred 2 1) [] 6 = 54 := by decide
  have h8 : acceptFrac threeQuartersPred [] 2 = (3 : ℚ) / 4 := by
    unfold acceptFrac; rw [h6]; norm_num
  have h9 : acceptFrac (oddMajPred threeQuartersPred 2 1) [] 6 = (27 : ℚ) / 32 := by
    unfold acceptFrac; rw [h7]; norm_num
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end PNP.Zachos88CollapseAndSharpnessTheorem
