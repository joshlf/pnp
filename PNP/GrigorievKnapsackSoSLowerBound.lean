/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KnapsackSymmetricPseudoExpCore
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Grigoriev–Laurent Sharp Linear `Ω(n)` Knapsack `SoS` Degree Lower Bound & Matching Upper Bound

This module formalizes the exact Johnson-scheme / harmonic diagonalization and sharp linear `Ω(n)`
Sum-of-Squares (`SoS`) / Positivstellensatz degree lower bound for the Boolean Knapsack equation
`∑_{i < n} x_i = k + 1 / 2` over `{0, 1}^n`, together with the matching `2 * min (k + 1) (n - k) + 2`
upper bound:

1. **Johnson-Scheme Up/Down Operators & Harmonic Decomposition (`downOp`, `upOp`, `IsHarmonic`):**
   - Formalizes the Johnson-lattice lowering (`downOp`) and raising (`upOp`) operators on multilinear
     coefficient functions `Finset (Fin n) → ℚ`, proving the exact commutation relation
     `(downOp ∘ upOp - upOp ∘ downOp) g = (n - 2s) g` on degree-`s` functions (`downOp_upOp_comm`),
     and the exact diagonal action `downOp (upOp^[j] h) = j (n - 2t - j + 1) upOp^[j-1] h` on
     degree-`t` harmonic polynomials (`downOp_iterate_upOp_of_harmonic`).
   - Proves that every multilinear polynomial `q : QMLPoly n` of degree `≤ d` (`2 * d ≤ n`)
     decomposes explicitly modulo the Knapsack ideal `∑ x_i - b` into harmonic components
     `∑_{t = 0}^d polyOfHomog t (H t) + err * knapsackPoly n b` with `err.maxDeg < d`
     (`poly_knapsack_harmonic_decomp`).

2. **Harmonic Orthogonality & Exact `ℚ`-PSD Theorem (`knapsackPE_psd_up_to_degree`):**
   - Proves via inclusion–exclusion on harmonic supports that distinct harmonic degrees are
     `knapsackPE`-orthogonal (`knapsackPE_harmonic_orthog`) and that every degree-`t` harmonic
     polynomial `h` satisfies `knapsackPE n b (h^2) = λ_t(b) * ∑_{|R| = t} (h R)^2` with exact
     eigenvalue `λ_t(b) = (b)_t (n - b)_t / (n)_{2t}` (`knapsackPE_harmonic_sq`).
   - Deduces **Grigoriev (*Comput. Complex.* 2001) & Laurent (*MOR* 2003) Exact `ℚ`-PSD Theorem**: for
     `b = k + 1 / 2` (`k < n`) and `d ≤ min (k + 1) (min (n - k) (n / 2))`,
     `0 ≤ knapsackPE n (k + 1 / 2) (q * q)` for all `q` with `q.maxDeg ≤ d`.

3. **Sharp Linear `Ω(n)` `SoS` Degree Lower Bound & Matching Upper Bound:**
   - Packages `knapsackPE_is_pseudoExp : KnapsackSoSPseudoExp n (2 * d_max) (k + 1 / 2)`.
   - Proves **`grigoriev_knapsack_sos_degree_lb`**: EVERY `KnapsackSoSRefutation n (k + 1 / 2)`
     (and every `PolySoSRefutation (knapsackPolySystem n k)`) has degree at least
     `2 * min (k + 1) (n - k)` (and specifically `n ≤ π.degree` at `k = n / 2`).
   - Proves **`knapsack_sos_degree_upper_bound`**: constructs an explicit `KnapsackSoSRefutation`
     of degree at most `2 * min (k + 1) (n - k) + 2`.

## Relation to Prior Lean 4 Mechanizations

This module builds on `PNP.KnapsackSymmetricPseudoExpCore` and our published `SoS` infrastructure
(`PNP.SumOfSquaresCoreAndDuality`, `PNP.SoSAndSheraliAdamsAtlas`, `PNP.LovaszSchrijverPSDCore`),
complementing external Lean 4 algebraic proof-complexity formalizations including
`cslib-community/cslib-frontier` (`Logics/Propositional/Algebraic/SumOfSquares/*`,
`Logics/Propositional/Algebraic/SubsetSum.lean`) and `open-goat/pequalnp-proofs`
(`Defs/SearchSoS.lean`).

## References

- Dima Grigoriev, *Complexity of Positivstellensatz proofs for the knapsack*, Comput. Complex.
  10(2):139–154, 2001 (DOI 10.1007/s00037-001-8192-0).
- Monique Laurent, *Lower bound for the number of iterations in semidefinite hierarchies for the
  cut polytope*, Math. Oper. Res. 28(4):871–883, 2003.
- Adam Kurpisz, Samuli Leppänen, and Monaldo Mastrolilli, *Sum-of-squares hierarchy lower bounds
  for symmetric formulations*, Math. Program. 166:243–271, 2017 (FOCS 2016).
-/

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GrigorievKnapsackSoSLowerBound

open Classical
open PNP.FiniteSearch
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval)
open PNP.LovaszSchrijverPSDCore (cpLineqToQMLPoly qmlPoly_evalQ_var_eq qmlPoly_maxDeg_var_le)
open PNP.KnapsackSymmetricPseudoExpCore

/-! ## Section 1: Homogeneous Degree-`s` Polynomials & Johnson Up/Down Operators -/

/-- Homogeneous degree-`s` multilinear polynomial associated with `f : Finset (Fin n) → ℚ`. -/
noncomputable def polyOfHomog {n : Nat} (s : Nat) (f : Finset (Fin n) → ℚ) : QMLPoly n :=
  polyOfFinsetFn (Finset.univ.filter (fun S : Finset (Fin n) => S.card = s)) f

/-- Coefficient of `monoOfFinset S` in `polyOfHomog s f`. -/
theorem polyOfHomog_coeff {n s : Nat} (f : Finset (Fin n) → ℚ) (S : Finset (Fin n)) :
    (polyOfHomog s f).coeff (monoOfFinset S) = if S.card = s then f S else 0 := by
  dsimp only [polyOfHomog]
  rw [polyOfFinsetFn_coeff]
  simp

/-- Syntactic degree of `polyOfHomog s f` is at most `s`. -/
theorem polyOfHomog_maxDeg_le {n s : Nat} (f : Finset (Fin n) → ℚ) :
    (polyOfHomog s f).maxDeg ≤ s :=
  polyOfFinsetFn_maxDeg_le _ f fun _ hS => (Finset.mem_filter.mp hS).2.le

/-- Any polynomial `q` of syntactic degree `≤ d` is multilinearly equivalent to the sum of its
homogeneous parts over `0 ≤ s ≤ d`. -/
theorem poly_equiv_sum_polyOfHomog {n d : Nat} (q : QMLPoly n) (hq : q.maxDeg ≤ d) :
    q.Equiv ((List.range (d + 1)).foldr
      (fun s acc => (polyOfHomog s (fun S => q.coeff (monoOfFinset S))).add acc)
      (QMLPoly.zero n)) := by
  intro m
  rw [← monoOfFinset_toFinset m]
  let S := monoToFinset m
  have hfold : ∀ (xs : List Nat) (T : Finset (Fin n)), xs.Nodup →
      (xs.foldr (fun s acc => (polyOfHomog s (fun U => q.coeff (monoOfFinset U))).add acc)
        (QMLPoly.zero n)).coeff (monoOfFinset T) =
        if T.card ∈ xs then q.coeff (monoOfFinset T) else 0 := by
    intro xs T hnd
    induction xs with
    | nil => simp [QMLPoly.zero, QMLPoly.coeff, ratSum]
    | cons x rest ih =>
        obtain ⟨hx, hr⟩ := List.nodup_cons.mp hnd
        simp only [List.foldr_cons, QMLPoly.coeff_add, polyOfHomog_coeff, ih hr, List.mem_cons]
        by_cases hcard : T.card = x
        · simp [hcard, hx]
        · simp [hcard]
  have hrange := hfold (List.range (d + 1)) S List.nodup_range
  change q.coeff (monoOfFinset S) = _
  rw [hrange]
  by_cases hc : q.coeff (monoOfFinset S) = 0
  · simp [hc]
  · have hdeg := QMLPoly.deg_le_maxDeg_of_coeff_ne_zero (p := q) (m := monoOfFinset S) hc
    rw [monoOfFinset_deg] at hdeg
    have hmem : S.card ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
    simp [hmem]

/-- Johnson-lattice lowering operator `(downOp f)(R) = ∑_{i ∉ R} f(insert i R)`. -/
def downOp {n : Nat} (f : Finset (Fin n) → ℚ) (R : Finset (Fin n)) : ℚ :=
  ∑ i ∈ Finset.univ \ R, f (insert i R)

/-- Johnson-lattice raising operator `(upOp g)(S) = ∑_{i ∈ S} g(S.erase i)`. -/
def upOp {n : Nat} (g : Finset (Fin n) → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ i ∈ S, g (S.erase i)

/-- A multilinear coefficient function `h` is harmonic of degree `s` (`IsHarmonic n s h`) if
`s = 0` or `downOp h R = 0` on every subset `R` of cardinality `s - 1`. -/
def IsHarmonic (n s : Nat) (h : Finset (Fin n) → ℚ) : Prop :=
  s = 0 ∨ ∀ R : Finset (Fin n), R.card = s - 1 → downOp h R = 0

/-- Scaling preserves `IsHarmonic`. -/
theorem IsHarmonic.scale {n s : Nat} (c : ℚ) {h : Finset (Fin n) → ℚ}
    (hh : IsHarmonic n s h) : IsHarmonic n s (fun S => c * h S) := by
  rcases hh with rfl | hh
  · exact Or.inl rfl
  · refine Or.inr fun R hR => ?_
    have h0 := hh R hR
    dsimp only [downOp] at h0 ⊢
    rw [← Finset.mul_sum, h0, mul_zero]

/-- Pointwise addition preserves `IsHarmonic`. -/
theorem IsHarmonic.add {n s : Nat} {h₁ h₂ : Finset (Fin n) → ℚ}
    (h1 : IsHarmonic n s h₁) (h2 : IsHarmonic n s h₂) :
    IsHarmonic n s (fun S => h₁ S + h₂ S) := by
  rcases h1 with rfl | h1
  · exact Or.inl rfl
  · rcases h2 with h0 | h2
    · exact Or.inl h0
    · refine Or.inr fun R hR => ?_
      have hz1 := h1 R hR
      have hz2 := h2 R hR
      dsimp only [downOp] at hz1 hz2 ⊢
      rw [Finset.sum_add_distrib, hz1, hz2, add_zero]

/-- `IsHarmonic` holds trivially at degree `0`. -/
theorem isHarmonic_zero (n : Nat) (h : Finset (Fin n) → ℚ) : IsHarmonic n 0 h :=
  Or.inl rfl

/-- Exact Johnson up/down commutation identity on degree-`s` functions (`R.card = s`):
`downOp (upOp g) R - upOp (downOp g) R = (n - 2 * s) * g R`. -/
theorem downOp_upOp_comm {n s : Nat} (g : Finset (Fin n) → ℚ) (R : Finset (Fin n))
    (hR : R.card = s) :
    downOp (upOp g) R - upOp (downOp g) R = ((n : ℚ) - 2 * (s : ℚ)) * g R := by
  dsimp only [downOp, upOp]
  have h1 :
      (∑ i ∈ Finset.univ \ R, ∑ j ∈ insert i R, g ((insert i R).erase j)) =
        (∑ i ∈ Finset.univ \ R, g R) +
          ∑ i ∈ Finset.univ \ R, ∑ j ∈ R, g ((insert i R).erase j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiR : i ∉ R := (Finset.mem_sdiff.mp hi).2
    rw [Finset.sum_insert hiR, Finset.erase_insert hiR]
  have h2 :
      (∑ j ∈ R, ∑ i ∈ Finset.univ \ (R.erase j), g (insert i (R.erase j))) =
        (∑ j ∈ R, g R) +
          ∑ j ∈ R, ∑ i ∈ Finset.univ \ R, g (insert i (R.erase j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsplit : Finset.univ \ (R.erase j) = insert j (Finset.univ \ R) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      constructor
      · intro hx
        by_cases hxj : x = j
        · exact Or.inl hxj
        · exact Or.inr (fun hxR => hx ⟨hxj, hxR⟩)
      · rintro (rfl | hxR) h
        · exact h.1 rfl
        · exact hxR h.2
    have hj_not : j ∉ Finset.univ \ R := by simp [hj]
    rw [hsplit, Finset.sum_insert hj_not, Finset.insert_erase hj]
  have hswap :
      (∑ i ∈ Finset.univ \ R, ∑ j ∈ R, g ((insert i R).erase j)) =
        ∑ j ∈ R, ∑ i ∈ Finset.univ \ R, g (insert i (R.erase j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
    have hne : j ≠ i := fun h => (Finset.mem_sdiff.mp hi).2 (h.symm ▸ hj)
    have hset : (insert i R).erase j = insert i (R.erase j) := by
      ext x
      by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp [hxi, hxj, hne, hne.symm]
    rw [hset]
  have hcard1 : (Finset.univ \ R).card = n - s := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hR]
  have hle : s ≤ n := by
    rw [← hR]
    exact le_trans (Finset.card_le_univ R) (by simp)
  rw [h1, h2, hswap, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard1, hR,
    Nat.cast_sub hle]
  ring

/-- Action of `downOp` on iterated `upOp` applied to a harmonic function `h` of degree `t`:
for `1 ≤ j`, `t + j ≤ n`, and `S.card = t + j - 1`,
`downOp (upOp^[j] h) S = j * (n - 2t - j + 1) * (upOp^[j - 1] h) S`. -/
theorem downOp_iterate_upOp_of_harmonic {n t : Nat} {h : Finset (Fin n) → ℚ}
    (hh : IsHarmonic n t h) :
    ∀ (j : Nat) (S : Finset (Fin n)), 1 ≤ j → t + j ≤ n → S.card = t + j - 1 →
      downOp (upOp^[j] h) S =
        (j : ℚ) * ((n : ℚ) - 2 * (t : ℚ) - (j : ℚ) + 1) * (upOp^[j - 1] h) S := by
  intro j
  induction j with
  | zero => intro _ h1; omega
  | succ j' ih =>
      intro S _ hle hcard
      rw [Function.iterate_succ_apply']
      have hcomm := downOp_upOp_comm (upOp^[j'] h) S hcard
      cases j' with
      | zero =>
          simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.zero_sub] at hcomm hcard ⊢
          have hdh : upOp (downOp h) S = 0 := by
            rcases hh with rfl | hh
            · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
              simp [upOp, hS0]
            · dsimp only [upOp]
              refine Finset.sum_eq_zero fun i hi => ?_
              exact hh (S.erase i) (by rw [Finset.card_erase_of_mem hi, hcard]; omega)
          rw [hdh, sub_zero] at hcomm
          change downOp (upOp h) S = ((n : ℚ) - 2 * ((t + 1 - 1 : Nat) : ℚ)) * h S at hcomm
          rw [hcomm, show t + 1 - 1 = t by omega, show (1 : Nat) - 1 = 0 by rfl,
            Function.iterate_zero, id_eq]
          push_cast
          ring
      | succ j'' =>
          have hud : upOp (downOp (upOp^[j'' + 1] h)) S =
              ((j'' + 1 : Nat) : ℚ) * ((n : ℚ) - 2 * (t : ℚ) - ((j'' + 1 : Nat) : ℚ) + 1) *
                (upOp^[j'' + 1] h) S := by
            dsimp only [upOp]
            have hterm : ∀ i ∈ S,
                downOp (upOp^[j'' + 1] h) (S.erase i) =
                  ((j'' + 1 : Nat) : ℚ) * ((n : ℚ) - 2 * (t : ℚ) - ((j'' + 1 : Nat) : ℚ) + 1) *
                    (upOp^[j''] h) (S.erase i) := by
              intro i hi
              exact ih (S.erase i) (by omega) (by omega)
                (by rw [Finset.card_erase_of_mem hi, hcard]; omega)
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
            change _ * (upOp (upOp^[j''] h)) S = _
            rw [← Function.iterate_succ_apply' upOp j'' h]
          rw [hud] at hcomm
          have hEq : downOp (upOp (upOp^[j'' + 1] h)) S =
              ((n : ℚ) - 2 * ((t + (j'' + 1 + 1) - 1 : Nat) : ℚ)) * (upOp^[j'' + 1] h) S +
                ((j'' + 1 : Nat) : ℚ) * ((n : ℚ) - 2 * (t : ℚ) - ((j'' + 1 : Nat) : ℚ) + 1) *
                  (upOp^[j'' + 1] h) S := by
            linarith
          rw [hEq]
          simp only [Nat.succ_sub_one]
          have hsub : ((t + (j'' + 1 + 1) - 1 : Nat) : ℚ) = (t : ℚ) + (j'' : ℚ) + 1 := by
            have : t + (j'' + 1 + 1) - 1 = t + j'' + 1 := by omega
            rw [this]
            push_cast
            ring
          rw [hsub]
          push_cast
          ring

private theorem downOp_sub {n : Nat} (f g : Finset (Fin n) → ℚ) (R : Finset (Fin n)) :
    downOp (fun S => f S - g S) R = downOp f R - downOp g R := by
  dsimp only [downOp]
  rw [Finset.sum_sub_distrib]

private theorem downOp_sum {n : Nat} (xs : Finset Nat) (F : Nat → Finset (Fin n) → ℚ)
    (R : Finset (Fin n)) :
    downOp (fun S => ∑ j ∈ xs, F j S) R = ∑ j ∈ xs, downOp (F j) R := by
  dsimp only [downOp]
  rw [Finset.sum_comm]

/-! ## Section 2: Ideal Reduction of `upOp` & Harmonic Decomposition Modulo Knapsack -/

private def toggleElem {n : Nat} (i : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ S then S.erase i else insert i S

private theorem toggleElem_involutive {n : Nat} (i : Fin n) :
    Function.Involutive (@toggleElem n i) := by
  intro S
  by_cases h : i ∈ S <;> simp [toggleElem, h, Finset.notMem_erase, Finset.mem_insert_self]

private theorem sum_mem_eq_sum_not_mem {n : Nat} (i : Fin n) (F : Finset (Fin n) → ℚ) :
    (∑ S : Finset (Fin n), if i ∈ S then F S else 0) =
      ∑ R : Finset (Fin n), if i ∉ R then F (insert i R) else 0 := by
  let e : Equiv.Perm (Finset (Fin n)) := (toggleElem_involutive i).toPerm
  have h1 : (∑ S : Finset (Fin n), if i ∈ S then F S else 0) =
      ∑ R : Finset (Fin n), (if i ∈ e R then F (e R) else 0) :=
    (Equiv.sum_comp e (fun S => if i ∈ S then F S else 0)).symm
  rw [h1]
  refine Finset.sum_congr rfl fun R _ => ?_
  change (if i ∈ toggleElem i R then F (toggleElem i R) else 0) =
    if i ∉ R then F (insert i R) else 0
  dsimp only [toggleElem]
  by_cases hi : i ∈ R
  · have hnot : i ∉ R.erase i := Finset.notMem_erase i R
    simp [hi, hnot]
  · have hmem : i ∈ insert i R := Finset.mem_insert_self i R
    simp [hi, hmem]

/-- Exact multilinear evaluation of `polyOfHomog s f` on `a : Assignment n`. -/
theorem polyOfHomog_evalQ {n s : Nat} (f : Finset (Fin n) → ℚ) (a : Assignment n) :
    (polyOfHomog s f).evalQ a =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = s),
        f S * monoEvalQ (monoOfFinset S) a := by
  rw [QMLPoly.evalQ_eq_evalLinearQ, evalLinearQ_eq_finset_sum]
  have hcon : ∀ S : Finset (Fin n),
      (polyOfHomog s f).coeff (monoOfFinset S) * monoEvalQ (monoOfFinset S) a =
        if S.card = s then f S * monoEvalQ (monoOfFinset S) a else 0 := by
    intro S
    rw [polyOfHomog_coeff]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun S _ => hcon S, Finset.sum_filter]

private theorem monoEvalQ_ofFinset_eq_zero_of_false {n : Nat} {R : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ R) {a : Assignment n} (ha : a i = false) :
    monoEvalQ (monoOfFinset R) a = 0 := by
  have hvs : ∀ (vs : List (Fin n)), i ∈ vs → vs.all (fun w => a w) = false := by
    intro vs hmem
    induction vs with
    | nil => cases hmem
    | cons v rest ih =>
        simp only [List.mem_cons] at hmem
        simp only [List.all_cons, Bool.and_eq_false_eq_eq_false_or_eq_false]
        rcases hmem with rfl | hr
        · exact Or.inl ha
        · exact Or.inr (ih hr)
  simp [monoEvalQ, Monomial.eval, hvs _ ((mem_monoOfFinset_vars R i).mpr hi)]

private theorem assignWeight_eq_finset_sum {n : Nat} (a : Assignment n) :
    (assignWeight a : ℚ) = ∑ i : Fin n, if a i then (1 : ℚ) else 0 := by
  dsimp only [assignWeight]
  have hgen : ∀ xs : List (Fin n), xs.Nodup →
      ((xs.filter (fun i => a i)).length : ℚ) =
        ∑ i ∈ xs.toFinset, if a i then (1 : ℚ) else 0 := by
    intro xs hnd
    induction xs with
    | nil => simp
    | cons x rest ih =>
        obtain ⟨hx, hr⟩ := List.nodup_cons.mp hnd
        rw [List.filter_cons, List.toFinset_cons, Finset.sum_insert (by simp [hx])]
        cases hax : a x
        · simp [ih hr]
        · simp [ih hr, add_comm]
  rw [hgen (List.finRange n) (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext v; simp [List.mem_finRange]
  rw [hfin]

/-- Raising `upOp g` on degree `s` agrees modulo `knapsackPoly n b` with `(b - s) * g`:
`polyOfHomog (s + 1) (upOp g) ≡ (polyOfHomog s g).scale (b - s) + (polyOfHomog s g).mul (knapsackPoly n b)`. -/
theorem polyOfHomog_upOp_equiv {n s : Nat} (b : ℚ) (g : Finset (Fin n) → ℚ) :
    (polyOfHomog (s + 1) (upOp g)).Equiv
      (((polyOfHomog s g).scale (b - (s : ℚ))).add ((polyOfHomog s g).mul (knapsackPoly n b))) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, knapsackPoly_evalQ,
    polyOfHomog_evalQ (upOp g) a, polyOfHomog_evalQ g a]
  have hup_expand :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = s + 1),
        upOp g S * monoEvalQ (monoOfFinset S) a) =
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = s),
        g R * (∑ i ∈ Finset.univ \ R, monoEvalQ (monoOfFinset (insert i R)) a) := by
    have hlhs :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = s + 1),
          upOp g S * monoEvalQ (monoOfFinset S) a) =
        ∑ i : Fin n, ∑ S : Finset (Fin n),
          if i ∈ S then
            (if S.card = s + 1 then g (S.erase i) * monoEvalQ (monoOfFinset S) a else 0)
          else 0 := by
      rw [Finset.sum_filter]
      have hmove :
          (∑ S : Finset (Fin n),
            if S.card = s + 1 then upOp g S * monoEvalQ (monoOfFinset S) a else 0) =
          ∑ S : Finset (Fin n), ∑ i : Fin n,
            if i ∈ S then
              (if S.card = s + 1 then g (S.erase i) * monoEvalQ (monoOfFinset S) a else 0)
            else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S.card = s + 1
        · simp only [hS, ↓reduceIte, upOp, Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter]
        · simp [hS]
      rw [hmove, Finset.sum_comm]
    have hrhs :
        (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = s),
          g R * (∑ i ∈ Finset.univ \ R, monoEvalQ (monoOfFinset (insert i R)) a)) =
        ∑ i : Fin n, ∑ R : Finset (Fin n),
          if i ∉ R then
            (if (insert i R).card = s + 1 then
              g ((insert i R).erase i) * monoEvalQ (monoOfFinset (insert i R)) a else 0)
          else 0 := by
      rw [Finset.sum_filter]
      have hmove :
          (∑ R : Finset (Fin n),
            if R.card = s then
              g R * (∑ i ∈ Finset.univ \ R, monoEvalQ (monoOfFinset (insert i R)) a)
            else 0) =
          ∑ R : Finset (Fin n), ∑ i : Fin n,
            if i ∉ R then
              (if (insert i R).card = s + 1 then
                g ((insert i R).erase i) * monoEvalQ (monoOfFinset (insert i R)) a else 0)
            else 0 := by
        refine Finset.sum_congr rfl fun R _ => ?_
        have hstep :
            (∑ i : Fin n,
              if i ∉ R then
                (if (insert i R).card = s + 1 then
                  g ((insert i R).erase i) * monoEvalQ (monoOfFinset (insert i R)) a else 0)
              else 0) =
            ∑ i ∈ Finset.univ \ R,
              (if R.card + 1 = s + 1 then g R * monoEvalQ (monoOfFinset (insert i R)) a else 0) := by
          rw [← Finset.sum_filter]
          have hflt : Finset.univ.filter (fun i : Fin n => i ∉ R) = Finset.univ \ R := by
            ext i; simp
          rw [hflt]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hni : i ∉ R := (Finset.mem_sdiff.mp hi).2
          rw [Finset.card_insert_of_notMem hni, Finset.erase_insert hni]
        rw [hstep]
        by_cases hR : R.card = s
        · have hR1 : R.card + 1 = s + 1 := by omega
          simp only [hR, hR1, ↓reduceIte, Finset.mul_sum]
        · have hR1 : R.card + 1 ≠ s + 1 := by omega
          simp [hR, hR1]
      rw [hmove, Finset.sum_comm]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun i _ => sum_mem_eq_sum_not_mem i _
  rw [hup_expand]
  have hvar_sum : ∀ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = s),
      g R * (∑ i ∈ Finset.univ \ R, monoEvalQ (monoOfFinset (insert i R)) a) =
        ((b - (s : ℚ)) + ((assignWeight a : ℚ) - b)) * (g R * monoEvalQ (monoOfFinset R) a) := by
    intro R hR
    have hRcard : R.card = s := (Finset.mem_filter.mp hR).2
    have hmul_var : ∀ i : Fin n,
        monoEvalQ (monoOfFinset (insert i R)) a =
          (if a i then (1 : ℚ) else 0) * monoEvalQ (monoOfFinset R) a := by
      intro i
      have heq : monoOfFinset (insert i R) = (Monomial.var i).mul (monoOfFinset R) := by
        rw [← Finset.singleton_union, monoOfFinset_union, monoOfFinset_singleton]
      rw [heq, monoEvalQ_mul]
      congr 1
      cases hai : a i <;> simp [monoEvalQ, Monomial.eval, Monomial.var, hai]
    have hsum_R : (∑ i ∈ R, (if a i then (1 : ℚ) else 0) * monoEvalQ (monoOfFinset R) a) =
        (s : ℚ) * monoEvalQ (monoOfFinset R) a := by
      have hconst : ∀ i ∈ R,
          (if a i then (1 : ℚ) else 0) * monoEvalQ (monoOfFinset R) a =
            monoEvalQ (monoOfFinset R) a := by
        intro i hi
        cases hai : a i
        · rw [monoEvalQ_ofFinset_eq_zero_of_false hi hai]; simp
        · simp
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hRcard]
    have hfull :
        (∑ i ∈ Finset.univ \ R, monoEvalQ (monoOfFinset (insert i R)) a) +
          (s : ℚ) * monoEvalQ (monoOfFinset R) a =
        (assignWeight a : ℚ) * monoEvalQ (monoOfFinset R) a := by
      rw [Finset.sum_congr rfl (fun i _ => hmul_var i), ← hsum_R]
      have hpart := Finset.sum_sdiff (Finset.subset_univ R)
        (f := fun x : Fin n => (if a x then (1 : ℚ) else 0) * monoEvalQ (monoOfFinset R) a)
      rw [hpart, ← Finset.sum_mul, assignWeight_eq_finset_sum]
    have hmain : ∑ i ∈ Finset.univ \ R, monoEvalQ (monoOfFinset (insert i R)) a =
        ((assignWeight a : ℚ) - (s : ℚ)) * monoEvalQ (monoOfFinset R) a := by
      linarith
    rw [hmain]
    ring
  rw [Finset.sum_congr rfl hvar_sum, ← Finset.mul_sum]
  ring

/-- Iterated `upOp` reduces modulo `knapsackPoly n b`:
for any `t, j : Nat` and `h`, there exists `err : QMLPoly n` with `err.maxDeg ≤ t + j - 1`
(`err = QMLPoly.zero n` at `j = 0`) and
`(polyOfHomog (t + j) (upOp^[j] h)).Equiv
  (((polyOfHomog t h).scale (fallingFact (b - t) j)).add (err.mul (knapsackPoly n b)))`. -/
theorem polyOfHomog_iterate_upOp_equiv {n t : Nat} (b : ℚ) (h : Finset (Fin n) → ℚ) :
    ∀ j : Nat, ∃ err : QMLPoly n,
      (j = 0 → err = QMLPoly.zero n) ∧
      err.maxDeg ≤ t + j - 1 ∧
      (polyOfHomog (t + j) (upOp^[j] h)).Equiv
        (((polyOfHomog t h).scale (fallingFact (b - (t : ℚ)) j)).add
          (err.mul (knapsackPoly n b))) := by
  intro j
  induction j with
  | zero =>
      refine ⟨QMLPoly.zero n, fun _ => rfl, ?_, ?_⟩
      · simp [QMLPoly.maxDeg, QMLPoly.zero]
      · refine qmlPoly_equiv_of_forall_eval fun a => ?_
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, fallingFact_zero, one_mul]
        have hz : (QMLPoly.zero n).evalQ a = 0 := by simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
        rw [hz, zero_mul, add_zero]
        simp only [Function.iterate_zero, id_eq, Nat.add_zero, add_zero]
  | succ j' ih =>
      obtain ⟨err', _, herr'_deg, heq'⟩ := ih
      let stepPoly := polyOfHomog (t + j') (upOp^[j'] h)
      have hstep := polyOfHomog_upOp_equiv (s := t + j') b (upOp^[j'] h)
      let c := b - ((t + j' : Nat) : ℚ)
      refine ⟨(err'.scale c).add stepPoly, fun h0 => by omega, ?_, ?_⟩
      · have hdeg1 : (err'.scale c).maxDeg ≤ t + j' := by
          refine le_trans (QMLPoly.maxDeg_scale_le c err') ?_
          omega
        have hdeg2 : stepPoly.maxDeg ≤ t + j' := polyOfHomog_maxDeg_le _
        have hsum := le_trans (QMLPoly.maxDeg_add_le (err'.scale c) stepPoly) (max_le hdeg1 hdeg2)
        omega
      · refine qmlPoly_equiv_of_forall_eval fun a => ?_
        have h1 := QMLPoly.evalQ_eq_of_equiv hstep a
        have h2 := QMLPoly.evalQ_eq_of_equiv heq' a
        rw [show t + (j' + 1) = (t + j') + 1 by omega, Function.iterate_succ_apply']
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, QMLPoly.evalQ_add,
          QMLPoly.evalQ_scale]
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul] at h1 h2
        rw [h1, h2]
        have hff : fallingFact (b - (t : ℚ)) (j' + 1) =
            fallingFact (b - (t : ℚ)) j' * (b - ((t + j' : Nat) : ℚ)) := by
          rw [fallingFact_succ]
          push_cast
          ring
        dsimp only [c, stepPoly]
        rw [hff]
        ring

/-- Every degree-`r` coefficient function `v` (`2 * r ≤ n`) decomposes into harmonic components
`v S = ∑_{j = 0}^r (upOp^[j] (H (r - j))) S` on all subsets `S` of cardinality `r`. -/
theorem homog_harmonic_decomp {n : Nat} :
    ∀ (r : Nat), 2 * r ≤ n → ∀ (v : Finset (Fin n) → ℚ),
      ∃ H : Nat → Finset (Fin n) → ℚ,
        (∀ t ≤ r, IsHarmonic n t (H t)) ∧
        ∀ S : Finset (Fin n), S.card = r →
          v S = ∑ j ∈ Finset.range (r + 1), (upOp^[j] (H (r - j))) S := by
  intro r
  induction r with
  | zero =>
      intro _ v
      refine ⟨fun t => if t = 0 then v else fun _ => 0, fun t _ => ?_, fun S _ => ?_⟩
      · by_cases ht : t = 0
        · subst ht; simpa using isHarmonic_zero n v
        · simp only [ht, ↓reduceIte]
          exact Or.inr fun _ _ => by simp [downOp]
      · simp
  | succ r' ih =>
      intro hr v
      obtain ⟨A, hA_harm, hA_eq⟩ := ih (by omega) (downOp v)
      let cden : Nat → ℚ := fun t =>
        (((r' - t + 1 : Nat) : ℚ) * ((n : ℚ) - 2 * (t : ℚ) - ((r' - t : Nat) : ℚ)))
      have hcden_ne : ∀ t ≤ r', cden t ≠ 0 := by
        intro t ht
        dsimp only [cden]
        have h1 : (((r' - t + 1 : Nat) : ℚ)) ≠ 0 := by exact_mod_cast (by omega : r' - t + 1 ≠ 0)
        have h2_lt : 2 * t + (r' - t) < n := by omega
        have h2 : (n : ℚ) - 2 * (t : ℚ) - ((r' - t : Nat) : ℚ) ≠ 0 := by
          have hcast : ((2 * t + (r' - t) : Nat) : ℚ) < (n : ℚ) := by exact_mod_cast h2_lt
          push_cast at hcast
          linarith
        exact mul_ne_zero h1 h2
      let Hlow : Nat → Finset (Fin n) → ℚ := fun t S => (1 / cden t) * A t S
      let Htop : Finset (Fin n) → ℚ := fun S =>
        v S - ∑ j ∈ Finset.range (r' + 1), (upOp^[j + 1] (Hlow (r' - j))) S
      let H : Nat → Finset (Fin n) → ℚ := fun t => if t = r' + 1 then Htop else Hlow t
      refine ⟨H, fun t ht => ?_, fun S hS => ?_⟩
      · by_cases htop : t = r' + 1
        · subst htop
          simp only [H, ↓reduceIte]
          refine Or.inr fun R hR => ?_
          have hRcard : R.card = r' := by omega
          dsimp only [Htop]
          rw [downOp_sub, downOp_sum, hA_eq R hRcard]
          have hmatch :
              (∑ j ∈ Finset.range (r' + 1), downOp (upOp^[j + 1] (Hlow (r' - j))) R) =
              ∑ j ∈ Finset.range (r' + 1), (upOp^[j] (A (r' - j))) R := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjle : j ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hharm := (hA_harm (r' - j) (by omega)).scale (1 / cden (r' - j))
            have hdown := downOp_iterate_upOp_of_harmonic hharm (j + 1) R (by omega) (by omega)
              (by omega)
            have hup_scale : ∀ (k : Nat) (c : ℚ) (f : Finset (Fin n) → ℚ) (T : Finset (Fin n)),
                (upOp^[k] (fun U => c * f U)) T = c * (upOp^[k] f) T := by
              intro k c f
              induction k with
              | zero => intro T; rfl
              | succ k' ihk =>
                  intro T
                  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                  dsimp only [upOp]
                  rw [Finset.sum_congr rfl (fun i _ => ihk _), ← Finset.mul_sum]
            change downOp (upOp^[j + 1] (fun U => (1 / cden (r' - j)) * A (r' - j) U)) R = _
            rw [hdown]
            simp only [Nat.succ_sub_one, hup_scale]
            have hne := hcden_ne (r' - j) (by omega)
            have hce : ((j + 1 : Nat) : ℚ) * ((n : ℚ) - 2 * ((r' - j : Nat) : ℚ) -
                ((j + 1 : Nat) : ℚ) + 1) = cden (r' - j) := by
              dsimp only [cden]
              have hsub1 : r' - (r' - j) = j := by omega
              rw [hsub1]
              push_cast
              ring
            rw [hce]
            field_simp [hne]
          rw [hmatch, sub_self]
        · simp only [H, htop, ↓reduceIte]
          exact (hA_harm t (by omega)).scale (1 / cden t)
      · rw [Finset.sum_range_succ']
        simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
        have htop_eq : H (r' + 1) S = Htop S := by simp [H]
        have hrest_eq :
            (∑ j ∈ Finset.range (r' + 1), (upOp^[j + 1] (H (r' + 1 - (j + 1)))) S) =
            ∑ j ∈ Finset.range (r' + 1), (upOp^[j + 1] (Hlow (r' - j))) S := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hne : r' - j ≠ r' + 1 := by omega
          rw [show r' + 1 - (j + 1) = r' - j by omega]
          simp [H, hne]
        rw [htop_eq, hrest_eq]
        dsimp only [Htop]
        ring

/-- **Knapsack Harmonic Decomposition (`poly_knapsack_harmonic_decomp`):**
for any `q : QMLPoly n` with `q.maxDeg ≤ d` (`2 * d ≤ n`) and any `b : ℚ`, there exist
harmonic functions `H : Nat → Finset (Fin n) → ℚ` (`∀ t ≤ d, IsHarmonic n t (H t)`) and
an ideal multiplier `err : QMLPoly n` (`err.maxDeg ≤ d - 1`, with `err = QMLPoly.zero n` at `d = 0`)
such that:
`q ≡ ∑_{t = 0}^d polyOfHomog t (H t) + err * knapsackPoly n b`. -/
theorem poly_knapsack_harmonic_decomp {n d : Nat} (b : ℚ) (hd : 2 * d ≤ n)
    (q : QMLPoly n) (hq : q.maxDeg ≤ d) :
    ∃ (H : Nat → Finset (Fin n) → ℚ) (err : QMLPoly n),
      (∀ t ≤ d, IsHarmonic n t (H t)) ∧
      (d = 0 → err = QMLPoly.zero n) ∧
      err.maxDeg ≤ d - 1 ∧
      q.Equiv (((List.range (d + 1)).foldr (fun t acc => (polyOfHomog t (H t)).add acc)
        (QMLPoly.zero n)).add (err.mul (knapsackPoly n b))) := by
  have hhom : ∀ (r : Nat), r ≤ d → ∀ (v : Finset (Fin n) → ℚ),
      ∃ (Hr : Nat → Finset (Fin n) → ℚ) (errr : QMLPoly n),
        (∀ t ≤ d, IsHarmonic n t (Hr t)) ∧
        (r = 0 → errr = QMLPoly.zero n) ∧
        errr.maxDeg ≤ r - 1 ∧
        (polyOfHomog r v).Equiv
          (((List.range (d + 1)).foldr (fun t acc => (polyOfHomog t (Hr t)).add acc)
            (QMLPoly.zero n)).add (errr.mul (knapsackPoly n b))) := by
    intro r hr v
    obtain ⟨Hr0, hHr0_harm, hHr0_eq⟩ := homog_harmonic_decomp r (by omega) v
    have hstep : ∀ (j : Nat), j ≤ r →
        ∃ (errj : QMLPoly n),
          (j = 0 → errj = QMLPoly.zero n) ∧
          errj.maxDeg ≤ r - 1 ∧
          (polyOfHomog r (upOp^[j] (Hr0 (r - j)))).Equiv
            (((polyOfHomog (r - j) (Hr0 (r - j))).scale
              (fallingFact (b - ((r - j : Nat) : ℚ)) j)).add
              (errj.mul (knapsackPoly n b))) := by
      intro j hj
      obtain ⟨errj, h0, hdeg, heq⟩ :=
        polyOfHomog_iterate_upOp_equiv (t := r - j) b (Hr0 (r - j)) j
      rw [show r - j + j = r by omega] at heq hdeg
      exact ⟨errj, h0, hdeg, heq⟩
    choose errj herrj_0 herrj_deg herrj_eq using hstep
    let errr : QMLPoly n :=
      (List.range (r + 1)).foldr
        (fun j acc => (if h : j ≤ r then errj j h else QMLPoly.zero n).add acc)
        (QMLPoly.zero n)
    let Hr : Nat → Finset (Fin n) → ℚ := fun t S =>
      if ht : t ≤ r then fallingFact (b - (t : ℚ)) (r - t) * Hr0 t S else 0
    refine ⟨Hr, errr, fun t _ => ?_, fun hr0 => ?_, ?_, ?_⟩
    · by_cases ht : t ≤ r
      · simp only [Hr, ht, ↓reduceDIte]
        exact (hHr0_harm t ht).scale _
      · simp only [Hr, ht, ↓reduceDIte]
        by_cases ht0 : t = 0
        · exact Or.inl ht0
        · exact Or.inr fun _ _ => by simp [downOp]
    · subst hr0
      simp only [errr, List.range_succ, List.range_zero, List.nil_append, List.foldr_cons,
        List.foldr_nil, le_refl, ↓reduceDIte, herrj_0 0 (le_refl 0)]
      rfl
    · dsimp only [errr]
      have hfold_deg : ∀ (xs : List Nat), (∀ j ∈ xs, j ≤ r) →
          (xs.foldr (fun j acc => (if h : j ≤ r then errj j h else QMLPoly.zero n).add acc)
            (QMLPoly.zero n)).maxDeg ≤ r - 1 := by
        intro xs hxs
        induction xs with
        | nil => simp [QMLPoly.maxDeg, QMLPoly.zero]
        | cons j rest ih =>
            simp only [List.foldr_cons]
            have hj : j ≤ r := hxs j List.mem_cons_self
            refine le_trans (QMLPoly.maxDeg_add_le _ _)
              (max_le ?_ (ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
            simp only [hj, ↓reduceDIte]
            exact herrj_deg j hj
      exact hfold_deg (List.range (r + 1)) fun j hj => Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    · refine qmlPoly_equiv_of_forall_eval fun a => ?_
      rw [polyOfHomog_evalQ v a]
      have hv_split :
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
            v S * monoEvalQ (monoOfFinset S) a) =
          ∑ j ∈ Finset.range (r + 1),
            (polyOfHomog r (upOp^[j] (Hr0 (r - j)))).evalQ a := by
        have h1 : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
            v S * monoEvalQ (monoOfFinset S) a =
              ∑ j ∈ Finset.range (r + 1),
                (upOp^[j] (Hr0 (r - j))) S * monoEvalQ (monoOfFinset S) a := by
          intro S hS
          rw [hHr0_eq S (Finset.mem_filter.mp hS).2, Finset.sum_mul]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [polyOfHomog_evalQ]
      rw [hv_split]
      have hsum_step :
          (∑ j ∈ Finset.range (r + 1), (polyOfHomog r (upOp^[j] (Hr0 (r - j)))).evalQ a) =
          (∑ j ∈ Finset.range (r + 1),
            (polyOfHomog (r - j) (Hr (r - j))).evalQ a) +
            errr.evalQ a * (knapsackPoly n b).evalQ a := by
        have hper : ∀ j ∈ Finset.range (r + 1),
            (polyOfHomog r (upOp^[j] (Hr0 (r - j)))).evalQ a =
              (polyOfHomog (r - j) (Hr (r - j))).evalQ a +
                (if h : j ≤ r then errj j h else QMLPoly.zero n).evalQ a *
                  (knapsackPoly n b).evalQ a := by
          intro j hj
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have he := QMLPoly.evalQ_eq_of_equiv (herrj_eq j hjr) a
          rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul] at he
          rw [he]
          simp only [hjr, ↓reduceDIte]
          have hrj_le : r - j ≤ r := Nat.sub_le r j
          have hscale_eq : (polyOfHomog (r - j) (Hr (r - j))).evalQ a =
              fallingFact (b - ((r - j : Nat) : ℚ)) j *
                (polyOfHomog (r - j) (Hr0 (r - j))).evalQ a := by
            rw [polyOfHomog_evalQ, polyOfHomog_evalQ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            simp only [Hr, hrj_le, ↓reduceDIte, show r - (r - j) = j by omega]
            ring
          rw [hscale_eq]
        rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib]
        congr 1
        dsimp only [errr]
        have herr_sum : ∀ xs : List Nat, xs.Nodup →
            (xs.foldr (fun j acc => (if h : j ≤ r then errj j h else QMLPoly.zero n).add acc)
              (QMLPoly.zero n)).evalQ a * (knapsackPoly n b).evalQ a =
            ∑ j ∈ xs.toFinset,
              (if h : j ≤ r then errj j h else QMLPoly.zero n).evalQ a *
                (knapsackPoly n b).evalQ a := by
          intro xs hnd
          induction xs with
          | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
          | cons j rest ihxs =>
              obtain ⟨hj, hnd'⟩ := List.nodup_cons.mp hnd
              rw [List.foldr_cons, List.toFinset_cons, Finset.sum_insert (by simp [hj]),
                QMLPoly.evalQ_add, add_mul, ihxs hnd']
        rw [herr_sum (List.range (r + 1)) List.nodup_range, List.toFinset_range]
      rw [hsum_step]
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_mul]
      congr 1
      have hfold_d :
          ((List.range (d + 1)).foldr (fun t acc => (polyOfHomog t (Hr t)).add acc)
            (QMLPoly.zero n)).evalQ a =
          ∑ t ∈ Finset.range (d + 1), (polyOfHomog t (Hr t)).evalQ a := by
        have hgen : ∀ xs : List Nat, xs.Nodup →
            (xs.foldr (fun t acc => (polyOfHomog t (Hr t)).add acc) (QMLPoly.zero n)).evalQ a =
              ∑ t ∈ xs.toFinset, (polyOfHomog t (Hr t)).evalQ a := by
          intro xs hnd
          induction xs with
          | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
          | cons t rest iht =>
              obtain ⟨ht, hnd'⟩ := List.nodup_cons.mp hnd
              rw [List.foldr_cons, List.toFinset_cons, Finset.sum_insert (by simp [ht]),
                QMLPoly.evalQ_add, iht hnd']
        rw [hgen (List.range (d + 1)) List.nodup_range, List.toFinset_range]
      rw [hfold_d]
      have hsplit_d :
          (∑ t ∈ Finset.range (d + 1), (polyOfHomog t (Hr t)).evalQ a) =
          ∑ t ∈ Finset.range (r + 1), (polyOfHomog t (Hr t)).evalQ a := by
        have hsub : Finset.range (r + 1) ⊆ Finset.range (d + 1) :=
          fun x hx => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.succ_le_succ hr))
        rw [← Finset.sum_sdiff hsub]
        have hz : ∑ t ∈ Finset.range (d + 1) \ Finset.range (r + 1),
            (polyOfHomog t (Hr t)).evalQ a = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have ht_ge : r < t := by
            simp only [Finset.mem_sdiff, Finset.mem_range] at ht
            omega
          have hnt : ¬ (t ≤ r) := by omega
          rw [polyOfHomog_evalQ]
          refine Finset.sum_eq_zero fun S _ => ?_
          simp only [Hr, hnt, ↓reduceDIte, zero_mul]
        rw [hz, zero_add]
      rw [hsplit_d]
      refine Finset.sum_bij (fun j _ => r - j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_range] at hj₁ hj₂
        omega
      · intro t ht
        simp only [Finset.mem_range] at ht
        exact ⟨r - t, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
  have hsum_parts : ∀ (xs : List Nat), (∀ r ∈ xs, r ≤ d) →
      ∃ (H : Nat → Finset (Fin n) → ℚ) (err : QMLPoly n),
        (∀ t ≤ d, IsHarmonic n t (H t)) ∧
        (d = 0 → err = QMLPoly.zero n) ∧
        err.maxDeg ≤ d - 1 ∧
        (xs.foldr (fun r acc => (polyOfHomog r (fun S => q.coeff (monoOfFinset S))).add acc)
          (QMLPoly.zero n)).Equiv
          (((List.range (d + 1)).foldr (fun t acc => (polyOfHomog t (H t)).add acc)
            (QMLPoly.zero n)).add (err.mul (knapsackPoly n b))) := by
    intro xs hxs
    induction xs with
    | nil =>
        refine ⟨fun _ _ => 0, QMLPoly.zero n, fun t _ => ?_, fun _ => rfl,
          by simp [QMLPoly.maxDeg, QMLPoly.zero], ?_⟩
        · by_cases ht : t = 0
          · exact Or.inl ht
          · exact Or.inr fun _ _ => by simp [downOp]
        · refine qmlPoly_equiv_of_forall_eval fun a => ?_
          have h0 : ∀ ys : List Nat,
              (ys.foldr (fun t acc => (polyOfHomog t (fun _ => (0 : ℚ))).add acc)
                (QMLPoly.zero n)).evalQ a = 0 := by
            intro ys
            induction ys with
            | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
            | cons t rest ihy =>
                rw [List.foldr_cons, QMLPoly.evalQ_add, ihy, add_zero, polyOfHomog_evalQ]
                simp
          have h0d := h0 (List.range (d + 1))
          rw [QMLPoly.evalQ_add, QMLPoly.evalQ_mul, h0d]
          simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
    | cons r rest ih =>
        have hr : r ≤ d := hxs r List.mem_cons_self
        obtain ⟨Hr, errr, hHr_harm, herrr_0, herrr_deg, heqr⟩ :=
          hhom r hr (fun S => q.coeff (monoOfFinset S))
        obtain ⟨Hs, errs, hHs_harm, herrs_0, herrs_deg, heqs⟩ :=
          ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        refine ⟨fun t S => Hr t S + Hs t S, errr.add errs, fun t ht => ?_, fun hd0 => ?_, ?_, ?_⟩
        · exact (hHr_harm t ht).add (hHs_harm t ht)
        · subst hd0
          have hr0 : r = 0 := by omega
          rw [herrr_0 hr0, herrs_0 rfl]
          rfl
        · exact le_trans (QMLPoly.maxDeg_add_le errr errs)
            (max_le (le_trans herrr_deg (Nat.sub_le_sub_right hr 1)) herrs_deg)
        · refine qmlPoly_equiv_of_forall_eval fun a => ?_
          rw [List.foldr_cons, QMLPoly.evalQ_add]
          rw [QMLPoly.evalQ_eq_of_equiv heqr a, QMLPoly.evalQ_eq_of_equiv heqs a]
          simp only [QMLPoly.evalQ_add, QMLPoly.evalQ_mul]
          have hadd_poly :
              ((List.range (d + 1)).foldr (fun t acc => (polyOfHomog t (fun S => Hr t S + Hs t S)).add acc)
                (QMLPoly.zero n)).evalQ a =
              ((List.range (d + 1)).foldr (fun t acc => (polyOfHomog t (Hr t)).add acc)
                (QMLPoly.zero n)).evalQ a +
              ((List.range (d + 1)).foldr (fun t acc => (polyOfHomog t (Hs t)).add acc)
                (QMLPoly.zero n)).evalQ a := by
            have hgen : ∀ ys : List Nat,
                (ys.foldr (fun t acc => (polyOfHomog t (fun S => Hr t S + Hs t S)).add acc)
                  (QMLPoly.zero n)).evalQ a =
                (ys.foldr (fun t acc => (polyOfHomog t (Hr t)).add acc) (QMLPoly.zero n)).evalQ a +
                (ys.foldr (fun t acc => (polyOfHomog t (Hs t)).add acc) (QMLPoly.zero n)).evalQ a := by
              intro ys
              induction ys with
              | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
              | cons t resty ihy =>
                  simp only [List.foldr_cons, QMLPoly.evalQ_add, ihy]
                  have hp : (polyOfHomog t (fun S => Hr t S + Hs t S)).evalQ a =
                      (polyOfHomog t (Hr t)).evalQ a + (polyOfHomog t (Hs t)).evalQ a := by
                    simp only [polyOfHomog_evalQ, add_mul, Finset.sum_add_distrib]
                  rw [hp]
                  ring
            exact hgen (List.range (d + 1))
          rw [hadd_poly]
          ring
  obtain ⟨H, err, hH, herr0, herrdeg, heq⟩ :=
    hsum_parts (List.range (d + 1)) fun r hr => Nat.lt_succ_iff.mp (List.mem_range.mp hr)
  exact ⟨H, err, hH, herr0, herrdeg, (poly_equiv_sum_polyOfHomog q hq).trans heq⟩

/-! ## Section 3: Möbius Inversion, Harmonic Orthogonality & Grigoriev–Laurent Positivity -/

private theorem finset_powerset_neg_one_sum {n : Nat} (S : Finset (Fin n)) :
    (∑ W ∈ S.powerset, (-1 : ℚ) ^ W.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hTs hTim
        rw [Finset.mem_image] at hTim
        obtain ⟨W, _, rfl⟩ := hTim
        have haT : a ∈ insert a W := Finset.mem_insert_self a W
        exact ha (Finset.mem_powerset.mp hTs haT)
      rw [Finset.sum_union hdisj, Finset.sum_image (fun W₁ hW₁ W₂ hW₂ heq => by
        have h1 : a ∉ W₁ := fun h => ha (Finset.mem_powerset.mp hW₁ h)
        have h2 : a ∉ W₂ := fun h => ha (Finset.mem_powerset.mp hW₂ h)
        have he := congrArg (fun X => X.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using he)]
      have himg : (∑ W ∈ s.powerset, (-1 : ℚ) ^ (insert a W).card) =
          -(∑ W ∈ s.powerset, (-1 : ℚ) ^ W.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun W hW => ?_
        have haW : a ∉ W := fun h => ha (Finset.mem_powerset.mp hW h)
        rw [Finset.card_insert_of_notMem haW, pow_succ]
        ring
      rw [himg, add_neg_cancel]
      simp [Finset.insert_ne_empty a s]

/-- Möbius coefficient `∑_{V ⊆ U} (-1)^{|U| - |V|} G(V)` on `Finset (Fin n)`. -/
def mobiusCoeff {n : Nat} (G : Finset (Fin n) → ℚ) (U : Finset (Fin n)) : ℚ :=
  ∑ V ∈ U.powerset, (-1 : ℚ) ^ (U.card - V.card) * G V

/-- Möbius inversion on the Boolean subset lattice: `∑_{U ⊆ A} mobiusCoeff G U = G A`. -/
theorem mobius_finset_subset {n : Nat} (G : Finset (Fin n) → ℚ) (A : Finset (Fin n)) :
    ∑ U ∈ A.powerset, mobiusCoeff G U = G A := by
  dsimp only [mobiusCoeff]
  have hexp :
      (∑ U ∈ A.powerset, ∑ V ∈ U.powerset, (-1 : ℚ) ^ (U.card - V.card) * G V) =
      ∑ V ∈ A.powerset, G V *
        (∑ U ∈ A.powerset.filter (fun U => V ⊆ U), (-1 : ℚ) ^ (U.card - V.card)) := by
    have h1 :
        (∑ U ∈ A.powerset, ∑ V ∈ U.powerset, (-1 : ℚ) ^ (U.card - V.card) * G V) =
        ∑ U ∈ A.powerset, ∑ V ∈ A.powerset,
          if V ⊆ U then (-1 : ℚ) ^ (U.card - V.card) * G V else 0 := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext V
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hU), h⟩, fun h => h.2⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs <;> ring
  rw [hexp]
  have hinner : ∀ V ∈ A.powerset,
      (∑ U ∈ A.powerset.filter (fun U => V ⊆ U), (-1 : ℚ) ^ (U.card - V.card)) =
        if V = A then 1 else 0 := by
    intro V hV
    have hVA : V ⊆ A := Finset.mem_powerset.mp hV
    have hbij :
        (∑ U ∈ A.powerset.filter (fun U => V ⊆ U), (-1 : ℚ) ^ (U.card - V.card)) =
        ∑ W ∈ (A \ V).powerset, (-1 : ℚ) ^ W.card := by
      refine Finset.sum_bij (fun U _ => U \ V) ?_ ?_ ?_ ?_
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
        exact Finset.sdiff_subset_sdiff hU.1 (Finset.Subset.refl V)
      · intro U₁ hU₁ U₂ hU₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hU₁ hU₂
        have h1 : U₁ = (U₁ \ V) ∪ V := (Finset.sdiff_union_of_subset hU₁.2).symm
        have h2 : U₂ = (U₂ \ V) ∪ V := (Finset.sdiff_union_of_subset hU₂.2).symm
        rw [h1, h2, heq]
      · intro W hW
        have hWsub : W ⊆ A \ V := Finset.mem_powerset.mp hW
        refine ⟨W ∪ V, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset (hWsub.trans Finset.sdiff_subset) hVA,
            Finset.subset_union_right⟩
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxW | hxV, hnx⟩
            · exact hxW
            · exact False.elim (hnx hxV)
          · intro hxW
            exact ⟨Or.inl hxW, (Finset.mem_sdiff.mp (hWsub hxW)).2⟩
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_powerset] at hU
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU.2]
    rw [hbij, finset_powerset_neg_one_sum]
    by_cases hAV : A \ V = ∅
    · have hsub : A ⊆ V := Finset.sdiff_eq_empty_iff_subset.mp hAV
      have heq : V = A := Finset.Subset.antisymm hVA hsub
      simp [hAV, heq]
    · have hne : V ≠ A := fun h => hAV (by subst h; simp)
      simp [hAV, hne]
  have hsingle :
      (∑ V ∈ A.powerset, G V *
        (∑ U ∈ A.powerset.filter (fun U => V ⊆ U), (-1 : ℚ) ^ (U.card - V.card))) =
      ∑ V ∈ A.powerset, if V = A then G A else 0 := by
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [hinner V hV]
    by_cases hVA : V = A
    · subst hVA; simp
    · simp [hVA]
  rw [hsingle, Finset.sum_ite_eq']
  simp

/-- Any harmonic function `h` of degree `t` has vanishing sum `∑_{T ⊇ U, |T| = t} h(T) = 0`
for every subset `U` with `U.card < t`. -/
theorem harmonic_subset_sum_zero {n t : Nat} {h : Finset (Fin n) → ℚ} (hh : IsHarmonic n t h)
    {U : Finset (Fin n)} (hU : U.card < t) :
    ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ U ⊆ T), h T = 0 := by
  have htpos : 1 ≤ t := by omega
  rcases hh with rfl | hh_down
  · omega
  have hrhs0 :
      (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = t - 1 ∧ U ⊆ R),
        downOp h R) = 0 := by
    refine Finset.sum_eq_zero fun R hR => ?_
    exact hh_down R (Finset.mem_filter.mp hR).2.1
  have hlhs_eq :
      ((t - U.card : Nat) : ℚ) *
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ U ⊆ T), h T) =
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = t - 1 ∧ U ⊆ R),
        downOp h R := by
    have hlhs1 :
        ((t - U.card : Nat) : ℚ) *
          (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ U ⊆ T), h T) =
        ∑ i : Fin n, ∑ T : Finset (Fin n),
          if i ∈ T then
            (if T.card = t ∧ U ⊆ T ∧ i ∉ U then h T else 0)
          else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T.card = t ∧ U ⊆ T
      · have hcard_diff : (T \ U).card = t - U.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.2, hT.1]
        have hsum_i :
            (∑ i : Fin n, if i ∈ T then (if T.card = t ∧ U ⊆ T ∧ i ∉ U then h T else 0) else 0) =
            ∑ i ∈ T \ U, h T := by
          have hflt : Finset.univ.filter (fun i : Fin n => i ∈ T ∧ T.card = t ∧ U ⊆ T ∧ i ∉ U) =
              T \ U := by
            ext i; simp [hT.1, hT.2]
          have heq_f : ∀ i : Fin n,
              (if i ∈ T then (if T.card = t ∧ U ⊆ T ∧ i ∉ U then h T else 0) else 0) =
              (if (i ∈ T ∧ T.card = t ∧ U ⊆ T ∧ i ∉ U) then h T else 0) := by
            intro i
            by_cases hi : i ∈ T <;> by_cases hiu : i ∉ U <;> simp [hi, hT.1, hT.2, hiu]
          rw [Finset.sum_congr rfl (fun i _ => heq_f i), ← Finset.sum_filter, hflt]
        rw [hsum_i, Finset.sum_const, nsmul_eq_mul, hcard_diff]
        simp [hT]
      · have h0 : (if T.card = t ∧ U ⊆ T then ((t - U.card : Nat) : ℚ) * h T else 0) = 0 := by
          simp [hT]
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        have hn : ¬ (T.card = t ∧ U ⊆ T ∧ i ∉ U) := fun h => hT ⟨h.1, h.2.1⟩
        simp [hn]
    have hrhs1 :
        (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = t - 1 ∧ U ⊆ R),
          downOp h R) =
        ∑ i : Fin n, ∑ R : Finset (Fin n),
          if i ∉ R then
            (if (insert i R).card = t ∧ U ⊆ insert i R ∧ i ∉ U then h (insert i R) else 0)
          else 0 := by
      rw [Finset.sum_comm, Finset.sum_filter]
      have hmove :
          (∑ R : Finset (Fin n),
            if R.card = t - 1 ∧ U ⊆ R then downOp h R else 0) =
          ∑ R : Finset (Fin n), ∑ i : Fin n,
            if i ∉ R then
              (if (insert i R).card = t ∧ U ⊆ insert i R ∧ i ∉ U then h (insert i R) else 0)
            else 0 := by
        refine Finset.sum_congr rfl fun R _ => ?_
        by_cases hR : R.card = t - 1 ∧ U ⊆ R
        · simp only [hR.1, hR.2, and_self, ↓reduceIte, downOp]
          rw [← Finset.sum_filter]
          have hflt : Finset.univ.filter (fun i : Fin n => i ∉ R) = Finset.univ \ R := by
            ext i; simp
          have hstep :
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ R),
                if (insert i R).card = t ∧ U ⊆ insert i R ∧ i ∉ U then h (insert i R) else 0) =
              ∑ i ∈ Finset.univ \ R, h (insert i R) := by
            rw [hflt]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hni : i ∉ R := (Finset.mem_sdiff.mp hi).2
            have hnu : i ∉ U := fun h => hni (hR.2 h)
            have hcard : (insert i R).card = t := by
              rw [Finset.card_insert_of_notMem hni, hR.1]
              omega
            have hsub : U ⊆ insert i R := hR.2.trans (Finset.subset_insert i R)
            simp [hcard, hsub, hnu]
          rw [← hstep, Finset.sum_filter]
        · simp only [hR, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hni : i ∉ R
          · simp only [hni, ↓reduceIte]
            by_cases hcond : (insert i R).card = t ∧ U ⊆ insert i R ∧ i ∉ U
            · exfalso
              have hcard : R.card = t - 1 := by
                rw [Finset.card_insert_of_notMem hni] at hcond
                omega
              have hsub : U ⊆ R := fun u hu => by
                have := hcond.2.1 hu
                rcases Finset.mem_insert.mp this with rfl | huR
                · exact False.elim (hcond.2.2 hu)
                · exact huR
              exact hR ⟨hcard, hsub⟩
            · simp [hcond]
          · simp [hni]
      exact hmove
    rw [hlhs1, hrhs1]
    refine Finset.sum_congr rfl fun i _ => sum_mem_eq_sum_not_mem i _
  rw [hrhs0] at hlhs_eq
  have hne : ((t - U.card : Nat) : ℚ) ≠ 0 := by exact_mod_cast (by omega : t - U.card ≠ 0)
  exact (mul_eq_zero.mp hlhs_eq).resolve_left hne

private theorem mobius_harmonic_kernel {n r t : Nat} (b : ℚ) (h : Finset (Fin n) → ℚ)
    (hh : IsHarmonic n t h) (R : Finset (Fin n)) (hR : R.card = r) (hrt : r ≤ t) :
    (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t),
      h T * knapsackMoment n b (R ∪ T).card) =
    if r = t then knapsackAltSum n b t t * h R else 0 := by
  let G : Finset (Fin n) → ℚ := fun V => knapsackMoment n b (r + t - V.card)
  have hG : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t),
      h T * knapsackMoment n b (R ∪ T).card =
        h T * ∑ U ∈ R.powerset, if U ⊆ T then mobiusCoeff G U else 0 := by
    intro T hT
    congr 1
    have hTcard : T.card = t := (Finset.mem_filter.mp hT).2
    have hcard_u : (R ∪ T).card = r + t - (R ∩ T).card := by
      have h1 := Finset.card_union_add_card_inter R T
      omega
    rw [hcard_u]
    change G (R ∩ T) = _
    rw [← mobius_finset_subset G (R ∩ T), ← Finset.sum_filter]
    congr 1
    ext U
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
  rw [Finset.sum_congr rfl hG]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ U ∈ R.powerset,
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t),
          h T * (if U ⊆ T then mobiusCoeff G U else 0)) =
      ∑ U ∈ R.powerset, mobiusCoeff G U *
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ U ⊆ T), h T) := by
    refine Finset.sum_congr rfl fun U _ => ?_
    have hflt : ∀ U : Finset (Fin n),
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ U ⊆ T), h T) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t),
          if U ⊆ T then h T else 0 := by
      intro U
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp [and_assoc]
    simp_rw [hflt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> ring
  rw [hswap]
  by_cases heq : r = t
  · subst heq
    simp only [↓reduceIte]
    have honly :
        (∑ U ∈ R.powerset, mobiusCoeff G U *
          (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = r ∧ U ⊆ T), h T)) =
        mobiusCoeff G R * h R := by
      have hRmem : R ∈ R.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl R)
      rw [← Finset.sum_erase_add _ _ hRmem]
      have hzero :
          (∑ U ∈ R.powerset.erase R, mobiusCoeff G U *
            (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = r ∧ U ⊆ T), h T)) = 0 := by
        refine Finset.sum_eq_zero fun U hU => ?_
        have hne : U ≠ R := (Finset.mem_erase.mp hU).1
        have hsub : U ⊆ R := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
        have hlt : U.card < r := by
          rw [← hR]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        rw [harmonic_subset_sum_zero hh hlt, mul_zero]
      rw [hzero, zero_add]
      have hT_single : Finset.univ.filter (fun T : Finset (Fin n) => T.card = r ∧ R ⊆ T) = {R} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hTcard, hRT⟩
          exact (Finset.eq_of_subset_of_card_le hRT (by omega)).symm
        · intro hTR
          subst hTR
          exact ⟨hR, Finset.Subset.refl _⟩
      rw [hT_single, Finset.sum_singleton]
    rw [honly]
    congr 1
    dsimp only [mobiusCoeff, G]
    have hrange_split :
        (∑ V ∈ R.powerset, (-1 : ℚ) ^ (R.card - V.card) * knapsackMoment n b (r + r - V.card)) =
        ∑ l ∈ Finset.range (r + 1),
          ∑ V ∈ R.powersetCard l, (-1 : ℚ) ^ (r - l) * knapsackMoment n b (r + r - l) := by
      have hpow : R.powerset = (Finset.range (r + 1)).biUnion (fun l => R.powersetCard l) := by
        ext V
        simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        constructor
        · intro hVR
          have hcard : V.card ≤ R.card := Finset.card_le_card hVR
          exact ⟨V.card, by omega, hVR, rfl⟩
        · rintro ⟨_, _, hVR, _⟩
          exact hVR
      rw [hpow, Finset.sum_biUnion (fun l₁ _ l₂ _ hne => Finset.disjoint_left.mpr fun V hV1 hV2 =>
        hne ((Finset.mem_powersetCard.mp hV1).2.symm.trans (Finset.mem_powersetCard.mp hV2).2))]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun V hV => ?_
      rw [(Finset.mem_powersetCard.mp hV).2, hR]
    rw [hrange_split]
    have hconst_l :
        (∑ l ∈ Finset.range (r + 1),
          ∑ V ∈ R.powersetCard l, (-1 : ℚ) ^ (r - l) * knapsackMoment n b (r + r - l)) =
        ∑ l ∈ Finset.range (r + 1),
          (-1 : ℚ) ^ (r - l) * (Nat.choose r l : ℚ) * knapsackMoment n b (r + r - l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_const, Finset.card_powersetCard, hR, nsmul_eq_mul]
      ring
    rw [hconst_l]
    dsimp only [knapsackAltSum]
    refine Finset.sum_bij (fun m _ => r - m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_range] at hm₁ hm₂; omega
    · intro l hl; simp only [Finset.mem_range] at hl; exact ⟨r - l, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      simp only [Finset.mem_range] at hm
      have hch : Nat.choose r (r - m) = Nat.choose r m := Nat.choose_symm (by omega)
      rw [hch, show r + r - m = r + (r - m) by omega]
  · simp only [heq, ↓reduceIte]
    refine Finset.sum_eq_zero fun U hU => ?_
    have hsub : U ⊆ R := Finset.mem_powerset.mp hU
    have hlt : U.card < t := by
      have := Finset.card_le_card hsub
      omega
    rw [harmonic_subset_sum_zero hh hlt, mul_zero]

/-- **Harmonic Inner-Product Formula (`knapsackPE_harmonic_inner`):**
for `r ≤ t` and `IsHarmonic n t h`:
- if `r < t`, `knapsackPE n b ((polyOfHomog r f).mul (polyOfHomog t h)) = 0`;
- if `r = t`, `knapsackPE n b ((polyOfHomog t f).mul (polyOfHomog t h))` equals
  `knapsackAltSum n b t t * ∑_{|R| = t} f R * h R`. -/
theorem knapsackPE_harmonic_inner {n r t : Nat} (b : ℚ) (f h : Finset (Fin n) → ℚ)
    (hh : IsHarmonic n t h) (hrt : r ≤ t) :
    knapsackPE n b ((polyOfHomog r f).mul (polyOfHomog t h)) =
      if r = t then
        knapsackAltSum n b t t *
          ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = t), f R * h R
      else 0 := by
  dsimp only [knapsackPE]
  rw [evalLinearQ_mul_eq_finset_sum]
  have h1 :
      (∑ R : Finset (Fin n), ∑ T : Finset (Fin n),
        (polyOfHomog r f).coeff (monoOfFinset R) * (polyOfHomog t h).coeff (monoOfFinset T) *
          knapsackMono n b (monoOfFinset (R ∪ T))) =
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = r),
        f R * ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t),
          h T * knapsackMoment n b (R ∪ T).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hR : R.card = r
    · simp only [hR, ↓reduceIte, polyOfHomog_coeff, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T.card = t
      · simp only [hT, ↓reduceIte, knapsackMono, monoOfFinset_deg]
        ring
      · simp [hT]
    · simp [polyOfHomog_coeff, hR]
  rw [h1]
  have h2 :
      (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = r),
        f R * ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t),
          h T * knapsackMoment n b (R ∪ T).card) =
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = r),
        f R * (if r = t then knapsackAltSum n b t t * h R else 0) := by
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [mobius_harmonic_kernel b h hh R (Finset.mem_filter.mp hR).2 hrt]
  rw [h2]
  by_cases heq : r = t
  · subst heq
    simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => by ring
  · simp [heq]

/-- **Harmonic Orthogonality (`knapsackPE_harmonic_orthog`):**
for `s ≠ t` with `IsHarmonic n s h₁` and `IsHarmonic n t h₂`,
`knapsackPE n b ((polyOfHomog s h₁).mul (polyOfHomog t h₂)) = 0`. -/
theorem knapsackPE_harmonic_orthog {n s t : Nat} (b : ℚ) (h₁ h₂ : Finset (Fin n) → ℚ)
    (hh1 : IsHarmonic n s h₁) (hh2 : IsHarmonic n t h₂) (hne : s ≠ t) :
    knapsackPE n b ((polyOfHomog s h₁).mul (polyOfHomog t h₂)) = 0 := by
  rcases lt_or_gt_of_ne hne with hst | hts
  · simp [knapsackPE_harmonic_inner b h₁ h₂ hh2 (le_of_lt hst), hne]
  · rw [knapsackPE_eq_of_equiv (QMLPoly.mul_comm_equiv _ _)]
    simp [knapsackPE_harmonic_inner b h₂ h₁ hh1 (le_of_lt hts), hne.symm]

/-- **Harmonic Diagonal Eigenvalue (`knapsackPE_harmonic_sq`):**
for `2 * t ≤ n` and `IsHarmonic n t h`,
`knapsackPE n b ((polyOfHomog t h).mul (polyOfHomog t h)) = ((b)_t (n - b)_t / (n)_{2t}) * ∑_{|R| = t} (h R)^2`. -/
theorem knapsackPE_harmonic_sq {n t : Nat} (b : ℚ) (h : Finset (Fin n) → ℚ)
    (hh : IsHarmonic n t h) (ht : 2 * t ≤ n) :
    knapsackPE n b ((polyOfHomog t h).mul (polyOfHomog t h)) =
      (fallingFact b t * fallingFact ((n : ℚ) - b) t / fallingFact (n : ℚ) (2 * t)) *
        ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = t), h R * h R := by
  have ht' : t + t ≤ n := by omega
  simp only [knapsackPE_harmonic_inner b h h hh (le_refl t), ↓reduceIte]
  rw [knapsackAltSum_closed_form b ht', ← two_mul]

/-- **Grigoriev (*Comput. Complex.* 2001) & Laurent (*MOR* 2003) Exact `ℚ`-PSD Theorem
(`knapsackPE_psd_up_to_degree`):**
for `k < n`, `b = k + 1 / 2`, and every polynomial `q : QMLPoly n` with
`q.maxDeg ≤ min (k + 1) (min (n - k) (n / 2))`,
`0 ≤ knapsackPE n (k + 1 / 2) (q.mul q)`. -/
theorem knapsackPE_psd_up_to_degree {n k : Nat} (hk : k < n) (q : QMLPoly n)
    (hq : q.maxDeg ≤ min (k + 1) (min (n - k) (n / 2))) :
    0 ≤ knapsackPE n (knapsackHalfInt k) (q.mul q) := by
  let d := q.maxDeg
  have hd1 : d ≤ k + 1 := le_trans hq (min_le_left _ _)
  have hd2 : d ≤ n - k := le_trans hq (le_trans (min_le_right _ _) (min_le_left _ _))
  have hd3 : 2 * d ≤ n := by
    have h := le_trans hq (le_trans (min_le_right _ _) (min_le_right _ _))
    omega
  obtain ⟨H, err, hH_harm, herr0, herr_deg, heq⟩ :=
    poly_knapsack_harmonic_decomp (knapsackHalfInt k) hd3 q (le_refl d)
  let Q : QMLPoly n := (List.range (d + 1)).foldr (fun t acc => (polyOfHomog t (H t)).add acc)
    (QMLPoly.zero n)
  have hQ_deg : Q.maxDeg ≤ d := by
    dsimp only [Q]
    have hgen : ∀ xs : List Nat, (∀ t ∈ xs, t ≤ d) →
        (xs.foldr (fun t acc => (polyOfHomog t (H t)).add acc) (QMLPoly.zero n)).maxDeg ≤ d := by
      intro xs hxs
      induction xs with
      | nil => simp [QMLPoly.maxDeg, QMLPoly.zero]
      | cons t rest ih =>
          simp only [List.foldr_cons]
          refine le_trans (QMLPoly.maxDeg_add_le _ _)
            (max_le (le_trans (polyOfHomog_maxDeg_le _) (hxs t List.mem_cons_self))
              (ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
    exact hgen (List.range (d + 1)) fun t ht => Nat.lt_succ_iff.mp (List.mem_range.mp ht)
  have hsq_eq : knapsackPE n (knapsackHalfInt k) (q.mul q) =
      knapsackPE n (knapsackHalfInt k) (Q.mul Q) := by
    by_cases hd0 : d = 0
    · have herr_z : err = QMLPoly.zero n := herr0 hd0
      have hqQ : q.Equiv Q := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        have h1 := QMLPoly.evalQ_eq_of_equiv heq a
        change q.evalQ a = (Q.add (err.mul (knapsackPoly n (knapsackHalfInt k)))).evalQ a at h1
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_mul, herr_z] at h1
        simpa [QMLPoly.evalQ, QMLPoly.zero, ratSum] using h1
      exact knapsackPE_eq_of_equiv (QMLPoly.equiv_mul hqQ hqQ)
    · have hid_diff : (q.mul q).Equiv
          ((Q.mul Q).add (((q.add Q).mul err).mul (knapsackPoly n (knapsackHalfInt k)))) := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        have h1 := QMLPoly.evalQ_eq_of_equiv heq a
        change q.evalQ a = (Q.add (err.mul (knapsackPoly n (knapsackHalfInt k)))).evalQ a at h1
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_mul] at h1
        rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_mul, QMLPoly.evalQ_mul,
          QMLPoly.evalQ_mul, QMLPoly.evalQ_add, h1]
        ring
      have herr_lt : ((q.add Q).mul err).maxDeg < n := by
        have h1 := QMLPoly.maxDeg_mul_le (q.add Q) err
        have h2 := QMLPoly.maxDeg_add_le q Q
        omega
      rw [knapsackPE_eq_of_equiv hid_diff, knapsackPE_add,
        knapsackPE_annihilates_knapsack_eq _ _ herr_lt, add_zero]
  rw [hsq_eq]
  have hQ_diag : ∀ (xs : List Nat), xs.Nodup → (∀ t ∈ xs, t ≤ d) →
      knapsackPE n (knapsackHalfInt k)
        ((xs.foldr (fun t acc => (polyOfHomog t (H t)).add acc) (QMLPoly.zero n)).mul
          (xs.foldr (fun t acc => (polyOfHomog t (H t)).add acc) (QMLPoly.zero n))) =
      ∑ t ∈ xs.toFinset,
        knapsackPE n (knapsackHalfInt k) ((polyOfHomog t (H t)).mul (polyOfHomog t (H t))) := by
    intro xs hnd hxs
    induction xs with
    | nil =>
        simp only [List.foldr_nil, List.toFinset_nil, Finset.sum_empty]
        have hz : ((QMLPoly.zero n).mul (QMLPoly.zero n)).Equiv (QMLPoly.zero n) := by
          refine qmlPoly_equiv_of_forall_eval fun a => by
            rw [QMLPoly.evalQ_mul]
            simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
        rw [knapsackPE_eq_of_equiv hz, knapsackPE_zero]
    | cons t rest ih =>
        obtain ⟨ht_nin, hnd'⟩ := List.nodup_cons.mp hnd
        have ht_le : t ≤ d := hxs t List.mem_cons_self
        have hrest_le : ∀ y ∈ rest, y ≤ d := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
        let P := rest.foldr (fun u acc => (polyOfHomog u (H u)).add acc) (QMLPoly.zero n)
        have hcross_zero : knapsackPE n (knapsackHalfInt k) ((polyOfHomog t (H t)).mul P) = 0 := by
          dsimp only [P]
          clear ih
          have hgen_c : ∀ (ys : List Nat), t ∉ ys → ys.Nodup → (∀ y ∈ ys, y ≤ d) →
              knapsackPE n (knapsackHalfInt k)
                ((polyOfHomog t (H t)).mul
                  (ys.foldr (fun u acc => (polyOfHomog u (H u)).add acc) (QMLPoly.zero n))) = 0 := by
            intro ys hty hndy hys
            induction ys with
            | nil =>
                have hz : ((polyOfHomog t (H t)).mul (QMLPoly.zero n)).Equiv (QMLPoly.zero n) := by
                  refine qmlPoly_equiv_of_forall_eval fun a => by
                    rw [QMLPoly.evalQ_mul]
                    simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
                rw [List.foldr_nil, knapsackPE_eq_of_equiv hz, knapsackPE_zero]
            | cons u urest ihu =>
                simp only [List.foldr_cons]
                rw [knapsackPE_eq_of_equiv (QMLPoly.mul_add_equiv _ _ _), knapsackPE_add]
                have hne_tu : t ≠ u := fun h => hty (h ▸ List.mem_cons_self)
                have hu_le : u ≤ d := hys u List.mem_cons_self
                have h0 := knapsackPE_harmonic_orthog (knapsackHalfInt k) (H t) (H u)
                  (hH_harm t ht_le) (hH_harm u hu_le) hne_tu
                have htail := ihu (fun h => hty (List.mem_cons_of_mem _ h))
                  (List.nodup_cons.mp hndy).2 (fun y hy => hys y (List.mem_cons_of_mem _ hy))
                rw [h0, htail, zero_add]
          exact hgen_c rest ht_nin hnd' hrest_le
        have hexp_mul :
            (((polyOfHomog t (H t)).add P).mul ((polyOfHomog t (H t)).add P)).Equiv
            (((polyOfHomog t (H t)).mul (polyOfHomog t (H t))).add
              ((((polyOfHomog t (H t)).mul P).scale 2).add (P.mul P))) := by
          refine qmlPoly_equiv_of_forall_eval fun a => ?_
          simp only [QMLPoly.evalQ_add, QMLPoly.evalQ_mul, QMLPoly.evalQ_scale]
          ring
        rw [List.foldr_cons]
        change knapsackPE n (knapsackHalfInt k)
          (((polyOfHomog t (H t)).add P).mul ((polyOfHomog t (H t)).add P)) = _
        rw [knapsackPE_eq_of_equiv hexp_mul, knapsackPE_add, knapsackPE_add, knapsackPE_scale,
          hcross_zero, mul_zero, zero_add, List.toFinset_cons, Finset.sum_insert (by simp [ht_nin]),
          ih hnd' hrest_le]
  dsimp only [Q]
  rw [hQ_diag (List.range (d + 1)) List.nodup_range (fun t ht => Nat.lt_succ_iff.mp (List.mem_range.mp ht))]
  refine Finset.sum_nonneg fun t ht => ?_
  have htd : t ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_toFinset.mp ht))
  rw [knapsackPE_harmonic_sq (knapsackHalfInt k) (H t) (hH_harm t htd) (by omega)]
  refine mul_nonneg ?_ (Finset.sum_nonneg fun R _ => mul_self_nonneg _)
  exact div_nonneg
    (mul_nonneg (le_of_lt (fallingFact_halfInt_pos (by omega)))
      (le_of_lt (fallingFact_comp_halfInt_pos hk (by omega))))
    (le_of_lt (fallingFact_nat_pos (by omega)))

/-! ## Section 4: Sharp Linear `Ω(n)` `SoS` Degree Lower Bound for Knapsack -/

/-- Package Grigoriev's symmetric functional as a valid `KnapsackSoSPseudoExp n D (k + 1 / 2)`
for `D = 2 * min (k + 1) (min (n - k) (n / 2))`. -/
def knapsackPE_is_pseudoExp (n k : Nat) (hk : k < n) :
    KnapsackSoSPseudoExp n (2 * min (k + 1) (min (n - k) (n / 2))) (knapsackHalfInt k) where
  mono := knapsackMono n (knapsackHalfInt k)
  norm_one := knapsackPE_one n (knapsackHalfInt k)
  sq_nonneg q hq := knapsackPE_psd_up_to_degree hk q (by omega)
  ideal_zero r hr := by
    have hlt : r.maxDeg < n := by
      have h1 : min (k + 1) (min (n - k) (n / 2)) ≤ n / 2 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      omega
    exact knapsackPE_annihilates_knapsack_eq (knapsackHalfInt k) r hlt

/-- **Grigoriev (*Comput. Complex.* 2001) & Laurent (*MOR* 2003) Exact Linear `SoS` Degree Lower Bound
(`grigoriev_knapsack_sos_degree_lb`):**
for every `0 ≤ k < n`, every `KnapsackSoSRefutation n (k + 1 / 2)` requires degree at least
`2 * min (k + 1) (n - k)`. -/
theorem grigoriev_knapsack_sos_degree_lb {n k : Nat} (hk : k < n)
    (π : KnapsackSoSRefutation n (knapsackHalfInt k)) :
    2 * min (k + 1) (n - k) ≤ π.degree := by
  by_contra hlt
  have hdeg_lt : π.degree < 2 * min (k + 1) (n - k) := Nat.lt_of_not_ge hlt
  have hsq : ∀ t ∈ π.sqTerms, 2 * t.poly.maxDeg ≤ 2 * min (k + 1) (min (n - k) (n / 2)) := by
    intro t ht
    have ht_deg : 2 * t.poly.maxDeg ≤ π.degree :=
      (sqTermsDegree_le_iff π.sqTerms π.degree).mp (le_max_left _ _) t ht
    have h1 : t.poly.maxDeg < min (k + 1) (n - k) := by omega
    have h2 : min (k + 1) (n - k) ≤ n / 2 + 1 := by omega
    omega
  have hid : π.idealMult.terms ≠ [] → π.idealMult.maxDeg < n := by
    intro hne
    have h1 : π.idealMult.maxDeg + 1 ≤ π.degree := by
      have h2 : (if π.idealMult.terms = [] then 0 else π.idealMult.maxDeg + 1) ≤ π.degree :=
        le_max_right _ _
      simpa [hne] using h2
    have h2 : 2 * min (k + 1) (n - k) ≤ n + 1 := by omega
    omega
  have hval : knapsackPE n (knapsackHalfInt k)
      ((sqTermsPoly π.sqTerms).add (π.idealMult.mul (knapsackPoly n (knapsackHalfInt k)))) = -1 := by
    rw [knapsackPE_eq_of_equiv π.refutes]
    simp
  have hsq_nn : 0 ≤ knapsackPE n (knapsackHalfInt k) (sqTermsPoly π.sqTerms) := by
    dsimp only [sqTermsPoly]
    have hgen : ∀ ts : List (SoSSquareTerm n),
        (∀ t ∈ ts, 2 * t.poly.maxDeg ≤ 2 * min (k + 1) (min (n - k) (n / 2))) →
        0 ≤ knapsackPE n (knapsackHalfInt k)
          (ts.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)) := by
      intro ts hts
      induction ts with
      | nil => simp
      | cons t rest ih =>
          simp only [List.foldr_cons, knapsackPE_add, knapsackPE_scale]
          refine add_nonneg (mul_nonneg t.coeff_nonneg ?_)
            (ih fun y hy => hts y (List.mem_cons_of_mem _ hy))
          exact knapsackPE_psd_up_to_degree hk t.poly (by have := hts t List.mem_cons_self; omega)
    exact hgen π.sqTerms hsq
  have hid_0 : knapsackPE n (knapsackHalfInt k)
      (π.idealMult.mul (knapsackPoly n (knapsackHalfInt k))) = 0 := by
    by_cases hnil : π.idealMult.terms = []
    · have hz : (π.idealMult.mul (knapsackPoly n (knapsackHalfInt k))).Equiv (QMLPoly.zero n) := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        rw [QMLPoly.evalQ_mul]
        have h0 : π.idealMult.evalQ a = 0 := by simp [QMLPoly.evalQ, hnil, ratSum]
        rw [h0, zero_mul]
        simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
      rw [knapsackPE_eq_of_equiv hz, knapsackPE_zero]
    · exact knapsackPE_annihilates_knapsack_eq (knapsackHalfInt k) π.idealMult (hid hnil)
  rw [knapsackPE_add, hid_0, add_zero] at hval
  linarith

/-- **PolySystem `SoS` Degree Lower Bound for `knapsackPolySystem n k` (`grigoriev_knapsack_poly_sos_degree_lb`):**
every `PolySoSRefutation (knapsackPolySystem n k)` (`k < n`) requires degree at least
`2 * min (k + 1) (n - k)`. -/
theorem grigoriev_knapsack_poly_sos_degree_lb {n k : Nat} (hk : k < n)
    (π : PolySoSRefutation (knapsackPolySystem n k)) :
    2 * min (k + 1) (n - k) ≤ π.degree := by
  by_contra hlt
  have hdeg_lt : π.degree < 2 * min (k + 1) (n - k) := Nat.lt_of_not_ge hlt
  have hsq : ∀ t ∈ π.sqTerms, 2 * t.poly.maxDeg ≤ 2 * min (k + 1) (min (n - k) (n / 2)) := by
    intro t ht
    have ht_deg : 2 * t.poly.maxDeg ≤ π.degree :=
      (sqTermsDegree_le_iff π.sqTerms π.degree).mp (le_max_left _ _) t ht
    have h1 : t.poly.maxDeg < min (k + 1) (n - k) := by omega
    have h2 : min (k + 1) (n - k) ≤ n / 2 + 1 := by omega
    omega
  have haxDeg : ∀ t ∈ π.axTerms, 2 * t.mult.maxDeg + 1 ≤ π.degree := by
    have hgen : ∀ (ts : List (PolySoSAxiomTerm n)) (init : Nat),
        ts.foldl (fun d t => max d (2 * t.mult.maxDeg + 1)) init ≤ π.degree →
        ∀ t ∈ ts, 2 * t.mult.maxDeg + 1 ≤ π.degree := by
      intro ts
      induction ts with
      | nil => intro _ _ _ h; cases h
      | cons t rest ih =>
          intro init h y hy
          simp only [List.foldl_cons] at h
          rcases List.mem_cons.mp hy with rfl | hmem
          · have hfold_ge : ∀ (ys : List (PolySoSAxiomTerm n)) (a : Nat),
                a ≤ ys.foldl (fun d s => max d (2 * s.mult.maxDeg + 1)) a := by
              intro ys
              induction ys with
              | nil => intro a; exact le_rfl
              | cons z zs ihz =>
                  intro a
                  simp only [List.foldl_cons]
                  exact le_trans (le_max_left _ _) (ihz _)
            exact le_trans (le_max_right _ _) (le_trans (hfold_ge rest _) h)
          · exact ih _ h y hmem
    exact hgen π.axTerms 0 (le_max_right _ _)
  have hval : knapsackPE n (knapsackHalfInt k) (polySoSCombPoly π.sqTerms π.axTerms) = -1 := by
    rw [knapsackPE_eq_of_equiv π.refutes]
    simp
  have hsq_nn : 0 ≤ knapsackPE n (knapsackHalfInt k) (sqTermsPoly π.sqTerms) := by
    dsimp only [sqTermsPoly]
    have hgen : ∀ ts : List (SoSSquareTerm n),
        (∀ t ∈ ts, 2 * t.poly.maxDeg ≤ 2 * min (k + 1) (min (n - k) (n / 2))) →
        0 ≤ knapsackPE n (knapsackHalfInt k)
          (ts.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)) := by
      intro ts hts
      induction ts with
      | nil => simp
      | cons t rest ih =>
          simp only [List.foldr_cons, knapsackPE_add, knapsackPE_scale]
          refine add_nonneg (mul_nonneg t.coeff_nonneg ?_)
            (ih fun y hy => hts y (List.mem_cons_of_mem _ hy))
          exact knapsackPE_psd_up_to_degree hk t.poly (by have := hts t List.mem_cons_self; omega)
    exact hgen π.sqTerms hsq
  have hax_0 : knapsackPE n (knapsackHalfInt k)
      (π.axTerms.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
        (QMLPoly.zero n)) = 0 := by
    have hgen : ∀ ts : List (PolySoSAxiomTerm n),
        (∀ t ∈ ts, t.ineq ∈ knapsackPolySystem n k) →
        (∀ t ∈ ts, 2 * t.mult.maxDeg + 1 ≤ π.degree) →
        knapsackPE n (knapsackHalfInt k)
          (ts.foldr
            (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
            (QMLPoly.zero n)) = 0 := by
      intro ts hmem hts
      induction ts with
      | nil => simp
      | cons t rest ih =>
          simp only [List.foldr_cons, knapsackPE_add, knapsackPE_scale]
          have htail := ih (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
            (fun y hy => hts y (List.mem_cons_of_mem _ hy))
          rw [htail, add_zero]
          have hdeg_lt_n : (t.mult.mul t.mult).maxDeg < n := by
            have hm := QMLPoly.maxDeg_mul_le t.mult t.mult
            have hd := hts t List.mem_cons_self
            have h2 : 2 * min (k + 1) (n - k) ≤ n + 1 := by omega
            omega
          have ht_mem := hmem t List.mem_cons_self
          dsimp only [knapsackPolySystem] at ht_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem
          rcases ht_mem with heq | heq
          · rw [heq]
            have hev : ((t.mult.mul t.mult).mul (cpLineqToQMLPoly (knapsackLowerIneq n k))).Equiv
                (((t.mult.mul t.mult).mul (knapsackPoly n (knapsackHalfInt k))).scale 2) :=
              (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _)
                (cpLineqToQMLPoly_knapsackLower_equiv n k)).trans
                  (QMLPoly.mul_scale_equiv 2 _ _)
            rw [knapsackPE_eq_of_equiv hev, knapsackPE_scale,
              knapsackPE_annihilates_knapsack_eq _ _ hdeg_lt_n, mul_zero, mul_zero]
          · rw [heq]
            have hev : ((t.mult.mul t.mult).mul (cpLineqToQMLPoly (knapsackUpperIneq n k))).Equiv
                (((t.mult.mul t.mult).mul (knapsackPoly n (knapsackHalfInt k))).scale (-2)) :=
              (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _)
                (cpLineqToQMLPoly_knapsackUpper_equiv n k)).trans
                  (QMLPoly.mul_scale_equiv (-2) _ _)
            rw [knapsackPE_eq_of_equiv hev, knapsackPE_scale,
              knapsackPE_annihilates_knapsack_eq _ _ hdeg_lt_n, mul_zero, mul_zero]
    exact hgen π.axTerms π.ineqs_valid haxDeg
  rw [polySoSCombPoly, knapsackPE_add, hax_0, add_zero] at hval
  linarith

/-- **Sharp Linear `Ω(n)` Specialization (`grigoriev_knapsack_half_linear_sos_degree_lb`):**
at `k = n / 2` (`1 ≤ n`), every `KnapsackSoSRefutation n (n / 2 + 1 / 2)` and every
`PolySoSRefutation (knapsackPolySystem n (n / 2))` requires degree at least `n`. -/
theorem grigoriev_knapsack_half_linear_sos_degree_lb {n : Nat} (hn : 1 ≤ n) :
    (∀ π : KnapsackSoSRefutation n (knapsackHalfInt (n / 2)), n ≤ π.degree) ∧
    (∀ π : PolySoSRefutation (knapsackPolySystem n (n / 2)), n ≤ π.degree) := by
  have hk : n / 2 < n := Nat.div_lt_self hn (by decide)
  have hmin : n ≤ 2 * min (n / 2 + 1) (n - n / 2) := by omega
  exact ⟨fun π => le_trans hmin (grigoriev_knapsack_sos_degree_lb hk π),
    fun π => le_trans hmin (grigoriev_knapsack_poly_sos_degree_lb hk π)⟩

/-! ## Section 5: Matching `2 * min (k + 1) (n - k) + 2` `SoS` Degree Upper Bound -/

/-- Falling-factorial polynomial `∏_{j = 0}^{m - 1} (P - j)` in `QMLPoly n`. -/
def fallingPoly {n : Nat} (P : QMLPoly n) : Nat → QMLPoly n
  | 0 => QMLPoly.one n
  | m + 1 => (fallingPoly P m).mul (P.sub (QMLPoly.const n (m : ℚ)))

/-- Syntactic degree of `fallingPoly P m` is at most `m` whenever `P.maxDeg ≤ 1`. -/
theorem fallingPoly_maxDeg_le {n m : Nat} {P : QMLPoly n} (hP : P.maxDeg ≤ 1) :
    (fallingPoly P m).maxDeg ≤ m := by
  induction m with
  | zero => simp [fallingPoly, QMLPoly.maxDeg, QMLPoly.one, Monomial.one, Monomial.deg]
  | succ m' ih =>
      dsimp only [fallingPoly]
      refine le_trans (QMLPoly.maxDeg_mul_le _ _) ?_
      have hsub : (P.sub (QMLPoly.const n (m' : ℚ))).maxDeg ≤ 1 := by
        dsimp only [QMLPoly.sub, QMLPoly.neg]
        exact le_trans (QMLPoly.maxDeg_add_le _ _)
          (max_le hP (le_trans (QMLPoly.maxDeg_scale_le _ _) (by simp)))
      omega

/-- Exact telescopic remainder identity:
`fallingPoly P m - fallingFact b m ≡ R * (P - b)` with `R.maxDeg ≤ m - 1`. -/
theorem fallingPoly_sub_const_factor {n : Nat} (P : QMLPoly n) (hP : P.maxDeg ≤ 1) (b : ℚ) :
    ∀ m : Nat, ∃ R : QMLPoly n,
      R.maxDeg ≤ m - 1 ∧
      ((fallingPoly P m).sub (QMLPoly.const n (fallingFact b m))).Equiv
        (R.mul (P.sub (QMLPoly.const n b))) := by
  intro m
  induction m with
  | zero =>
      refine ⟨QMLPoly.zero n, by simp [QMLPoly.maxDeg, QMLPoly.zero], ?_⟩
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      rw [qmlPoly_evalQ_sub, QMLPoly.evalQ_mul, fallingPoly, fallingFact_zero,
        QMLPoly.evalQ_one, QMLPoly.evalQ_const]
      have hz : (QMLPoly.zero n).evalQ a = 0 := by simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
      rw [hz, zero_mul, sub_self]
  | succ m' ih =>
      obtain ⟨R', hR'_deg, hR'_eq⟩ := ih
      refine ⟨(fallingPoly P m').add (R'.scale (b - (m' : ℚ))), ?_, ?_⟩
      · have h1 : (fallingPoly P m').maxDeg ≤ m' := fallingPoly_maxDeg_le hP
        have h2 : (R'.scale (b - (m' : ℚ))).maxDeg ≤ m' :=
          le_trans (QMLPoly.maxDeg_scale_le _ _) (by omega)
        have h3 := le_trans (QMLPoly.maxDeg_add_le _ _) (max_le h1 h2)
        omega
      · refine qmlPoly_equiv_of_forall_eval fun a => ?_
        have h1 := QMLPoly.evalQ_eq_of_equiv hR'_eq a
        rw [qmlPoly_evalQ_sub, QMLPoly.evalQ_const, QMLPoly.evalQ_mul, qmlPoly_evalQ_sub,
          QMLPoly.evalQ_const] at h1
        dsimp only [fallingPoly]
        rw [qmlPoly_evalQ_sub, QMLPoly.evalQ_mul, qmlPoly_evalQ_sub, QMLPoly.evalQ_const,
          QMLPoly.evalQ_const, QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          qmlPoly_evalQ_sub, QMLPoly.evalQ_const, fallingFact_succ]
        have hsub : (fallingPoly P m').evalQ a * (P.evalQ a - (m' : ℚ)) -
            fallingFact b m' * (b - (m' : ℚ)) =
            (fallingPoly P m').evalQ a * (P.evalQ a - b) +
            (b - (m' : ℚ)) * ((fallingPoly P m').evalQ a - fallingFact b m') := by ring
        rw [hsub, h1]
        ring

/-- Evaluation of `fallingPoly (sumVarsPoly n) m` on `a : Assignment n` equals
`fallingFact (assignWeight a) m`. -/
theorem fallingPoly_sumVars_evalQ {n m : Nat} (a : Assignment n) :
    (fallingPoly (sumVarsPoly n) m).evalQ a = fallingFact (assignWeight a : ℚ) m := by
  induction m with
  | zero => simp [fallingPoly, QMLPoly.evalQ_one]
  | succ m' ih =>
      dsimp only [fallingPoly]
      rw [QMLPoly.evalQ_mul, qmlPoly_evalQ_sub, sumVarsPoly_evalQ, QMLPoly.evalQ_const, ih,
        fallingFact_succ]

/-- Sum of complementary Boolean variables `∑_{i < n} (1 - x_i)`. -/
def sumCompVarsPoly (n : Nat) : QMLPoly n :=
  (List.finRange n).foldr (fun i acc => ((QMLPoly.one n).sub (QMLPoly.var i)).add acc)
    (QMLPoly.zero n)

/-- `sumCompVarsPoly n` has syntactic degree at most `1`. -/
theorem sumCompVarsPoly_maxDeg_le (n : Nat) : (sumCompVarsPoly n).maxDeg ≤ 1 := by
  dsimp only [sumCompVarsPoly]
  induction (List.finRange n) with
  | nil => simp [QMLPoly.maxDeg, QMLPoly.zero]
  | cons i rest ih =>
      simp only [List.foldr_cons]
      refine le_trans (QMLPoly.maxDeg_add_le _ _) (max_le ?_ ih)
      dsimp only [QMLPoly.sub, QMLPoly.neg]
      exact le_trans (QMLPoly.maxDeg_add_le _ _)
        (max_le (by simp [QMLPoly.maxDeg, QMLPoly.one, Monomial.one, Monomial.deg])
          (le_trans (QMLPoly.maxDeg_scale_le _ _) (qmlPoly_maxDeg_var_le i)))

/-- `sumCompVarsPoly n` evaluates to `(n - assignWeight a : ℚ)` on `a : Assignment n`. -/
theorem sumCompVarsPoly_evalQ {n : Nat} (a : Assignment n) :
    (sumCompVarsPoly n).evalQ a = ((n : ℚ) - (assignWeight a : ℚ)) := by
  dsimp only [sumCompVarsPoly]
  have hgen : ∀ xs : List (Fin n),
      (xs.foldr (fun i acc => ((QMLPoly.one n).sub (QMLPoly.var i)).add acc)
        (QMLPoly.zero n)).evalQ a =
      (xs.length : ℚ) - ((xs.filter (fun i => a i)).length : ℚ) := by
    intro xs
    induction xs with
    | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
    | cons i rest ih =>
        simp only [List.foldr_cons, QMLPoly.evalQ_add, qmlPoly_evalQ_sub, QMLPoly.evalQ_one,
          qmlPoly_evalQ_var_eq, ih, List.length_cons, List.filter_cons]
        cases a i
        · simp; ring
        · simp
  rw [hgen (List.finRange n), List.length_finRange]
  rfl

/-- Complementary monomial `∏_{i ∈ T} (1 - x_i)` as a `QMLPoly n`. -/
noncomputable def compMonoQMLPoly {n : Nat} (T : Finset (Fin n)) : QMLPoly n :=
  T.toList.foldr (fun i acc => ((QMLPoly.one n).sub (QMLPoly.var i)).mul acc) (QMLPoly.one n)

/-- `compMonoQMLPoly T` has syntactic degree at most `T.card`. -/
theorem compMonoQMLPoly_maxDeg_le {n : Nat} (T : Finset (Fin n)) :
    (compMonoQMLPoly T).maxDeg ≤ T.card := by
  dsimp only [compMonoQMLPoly]
  have hlen : T.toList.length = T.card := Finset.length_toList T
  rw [← hlen]
  induction T.toList with
  | nil => simp [QMLPoly.maxDeg, QMLPoly.one, Monomial.one, Monomial.deg]
  | cons i rest ih =>
      simp only [List.foldr_cons, List.length_cons]
      refine le_trans (QMLPoly.maxDeg_mul_le _ _) ?_
      have h1 : ((QMLPoly.one n).sub (QMLPoly.var i)).maxDeg ≤ 1 := by
        dsimp only [QMLPoly.sub, QMLPoly.neg]
        exact le_trans (QMLPoly.maxDeg_add_le _ _)
          (max_le (by simp [QMLPoly.maxDeg, QMLPoly.one, Monomial.one, Monomial.deg])
            (le_trans (QMLPoly.maxDeg_scale_le _ _) (qmlPoly_maxDeg_var_le i)))
      omega

private theorem fallingPoly_sumCompVars_evalQ {n m : Nat} (a : Assignment n) :
    (fallingPoly (sumCompVarsPoly n) m).evalQ a =
      fallingFact ((n - assignWeight a : Nat) : ℚ) m := by
  have hle : assignWeight a ≤ n := by
    dsimp only [assignWeight]
    have h1 := List.length_filter_le (fun i => a i) (List.finRange n)
    rwa [List.length_finRange] at h1
  induction m with
  | zero => simp [fallingPoly, QMLPoly.evalQ_one]
  | succ m' ih =>
      dsimp only [fallingPoly]
      rw [QMLPoly.evalQ_mul, qmlPoly_evalQ_sub, sumCompVarsPoly_evalQ, QMLPoly.evalQ_const, ih,
        fallingFact_succ, Nat.cast_sub hle]

private theorem prod_sub_nat_eq_choose_mul_fact (w m : Nat) :
    fallingFact (w : ℚ) m = ((Nat.choose w m * Nat.factorial m : Nat) : ℚ) := by
  induction m with
  | zero => simp
  | succ m' ih =>
      rw [fallingFact_succ, ih]
      by_cases hm : m' < w
      · have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m' ≤ w)
        have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m' + 1 ≤ w)
        have hfac : Nat.factorial (w - m') = (w - m') * Nat.factorial (w - (m' + 1)) := by
          rw [show w - m' = (w - (m' + 1)) + 1 by omega, Nat.factorial_succ]
        rw [hfac] at h1
        have hpos : 0 < Nat.factorial (w - (m' + 1)) := Nat.factorial_pos _
        have hnat : Nat.choose w (m' + 1) * Nat.factorial (m' + 1) =
            Nat.choose w m' * Nat.factorial m' * (w - m') := by
          nlinarith
        have hcast : ((Nat.choose w (m' + 1) * Nat.factorial (m' + 1) : Nat) : ℚ) =
            ((Nat.choose w m' * Nat.factorial m' : Nat) : ℚ) * ((w - m' : Nat) : ℚ) := by
          exact_mod_cast hnat
        have hsub : (w : ℚ) - (m' : ℚ) = ((w - m' : Nat) : ℚ) := by
          rw [Nat.cast_sub (by omega)]
        rw [hsub, ← hcast]
      · have hle : w ≤ m' := by omega
        have hc1 : Nat.choose w (m' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hc1, Nat.zero_mul, Nat.cast_zero]
        by_cases heq : w = m'
        · subst heq; simp
        · have hc0 : Nat.choose w m' = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hc0, Nat.zero_mul, Nat.cast_zero, zero_mul]

private theorem mono_evalQ_indicator {n : Nat} (T : Finset (Fin n)) (a : Assignment n) :
    (QMLPoly.ofMono (monoOfFinset T) 1).evalQ a =
      if T ⊆ Finset.univ.filter (fun i : Fin n => a i = true) then 1 else 0 := by
  rw [qmlPoly_evalQ_ofMono, one_mul]
  by_cases hsub : T ⊆ Finset.univ.filter (fun i : Fin n => a i = true)
  · simp only [hsub, ↓reduceIte]
    dsimp only [monoEvalQ, Monomial.eval]
    have hall : (monoOfFinset T).vars.all (fun v => a v) = true := by
      rw [List.all_eq_true]
      intro v hv
      have hvT := (mem_monoOfFinset_vars T v).mp hv
      exact (Finset.mem_filter.mp (hsub hvT)).2
    simp [hall]
  · simp only [hsub, ↓reduceIte]
    rw [Finset.not_subset] at hsub
    obtain ⟨i, hiT, hni⟩ := hsub
    have ha : a i = false := by
      cases hai : a i
      · rfl
      · exfalso; apply hni; simp [hai]
    exact monoEvalQ_ofFinset_eq_zero_of_false hiT ha

private theorem compMono_evalQ_indicator {n : Nat} (T : Finset (Fin n)) (a : Assignment n) :
    (compMonoQMLPoly T).evalQ a =
      if T ⊆ Finset.univ.filter (fun i : Fin n => a i = false) then 1 else 0 := by
  dsimp only [compMonoQMLPoly]
  have hgen : ∀ (ts : List (Fin n)),
      (ts.foldr (fun i acc => ((QMLPoly.one n).sub (QMLPoly.var i)).mul acc) (QMLPoly.one n)).evalQ a =
      if (∀ i ∈ ts, a i = false) then 1 else 0 := by
    intro ts
    induction ts with
    | nil => simp [QMLPoly.evalQ_one]
    | cons i rest ih =>
        simp only [List.foldr_cons, QMLPoly.evalQ_mul, qmlPoly_evalQ_sub, QMLPoly.evalQ_one,
          qmlPoly_evalQ_var_eq, ih, List.mem_cons]
        cases hai : a i <;> simp [hai]
  rw [hgen T.toList]
  have hiff : (∀ i ∈ T.toList, a i = false) ↔
      T ⊆ Finset.univ.filter (fun i : Fin n => a i = false) := by
    constructor
    · intro h i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i (Finset.mem_toList.mpr hi)⟩
    · intro h i hi
      exact (Finset.mem_filter.mp (h (Finset.mem_toList.mp hi))).2
  split_ifs with h1 h2 h2' <;>
    first
    | rfl
    | exact absurd (hiff.mp h1) h2
    | exact absurd (hiff.mpr h2') h1

private theorem assignWeight_eq_filter_card {n : Nat} (a : Assignment n) :
    assignWeight a = (Finset.univ.filter (fun i : Fin n => a i = true)).card := by
  dsimp only [assignWeight]
  have hnd : ((List.finRange n).filter (fun i => a i)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp [List.mem_filter, List.mem_finRange]

private theorem compWeight_eq_filter_card {n : Nat} (a : Assignment n) :
    n - assignWeight a = (Finset.univ.filter (fun i : Fin n => a i = false)).card := by
  rw [assignWeight_eq_filter_card]
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => a i = true))
      (Finset.univ.filter (fun i : Fin n => a i = false)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; cases e2
  have hunion : (Finset.univ.filter (fun i : Fin n => a i = true)) ∪
      (Finset.univ.filter (fun i : Fin n => a i = false)) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Bool.dichotomy]
    cases a i <;> simp
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- **Matching `SoS` Degree Upper Bound (`knapsack_sos_degree_upper_bound`):**
for every `0 ≤ k < n`, `∑_{i < n} x_i = k + 1 / 2` admits an explicit `KnapsackSoSRefutation`
of degree at most `2 * min (k + 1) (n - k) + 2`. -/
theorem knapsack_sos_degree_upper_bound {n k : Nat} (hk : k < n) :
    ∃ π : KnapsackSoSRefutation n (knapsackHalfInt k),
      π.degree ≤ 2 * min (k + 1) (n - k) + 2 := by
  let b := knapsackHalfInt k
  by_cases hside : k + 1 ≤ n - k
  · let m := k + 2
    let cneg := -fallingFact b m
    have hcpos : 0 < cneg := by
      dsimp only [cneg, m, b]
      rw [fallingFact_succ]
      have h1 : 0 < fallingFact (knapsackHalfInt k) (k + 1) :=
        fallingFact_halfInt_pos (le_refl _)
      have h2 : knapsackHalfInt k - ((k + 1 : Nat) : ℚ) = -(1 / 2 : ℚ) := by
        dsimp only [knapsackHalfInt]
        push_cast
        ring
      rw [h2]
      linarith
    let scalePos : ℚ := (Nat.factorial m : ℚ) / cneg
    have hscale_nn : 0 ≤ scalePos :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hcpos)
    let Ts := (Finset.univ.filter (fun T : Finset (Fin n) => T.card = m)).toList
    let sqTerms : List (SoSSquareTerm n) :=
      Ts.map (fun T => ⟨scalePos, hscale_nn, QMLPoly.ofMono (monoOfFinset T) 1⟩)
    obtain ⟨R, hR_deg, hR_eq⟩ := fallingPoly_sub_const_factor (sumVarsPoly n) (sumVarsPoly_maxDeg_le n) b m
    let idealMult := R.scale (-(1 / cneg))
    have href : ((sqTermsPoly sqTerms).add (idealMult.mul (knapsackPoly n b))).Equiv
        (QMLPoly.const n (-1)) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      have hsq_eval : (sqTermsPoly sqTerms).evalQ a =
          scalePos * (Nat.choose (assignWeight a) m : ℚ) := by
        dsimp only [sqTermsPoly, sqTerms]
        have hfold : ∀ ts : List (Finset (Fin n)), ts.Nodup →
            ((ts.map (fun T => (⟨scalePos, hscale_nn, QMLPoly.ofMono (monoOfFinset T) 1⟩ : SoSSquareTerm n))).foldr
              (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)).evalQ a =
            scalePos *
              ((ts.filter (fun T =>
                decide (T ⊆ Finset.univ.filter (fun i : Fin n => a i = true)))).length : ℚ) := by
          intro ts hnd
          induction ts with
          | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
          | cons T rest ih =>
              obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
                QMLPoly.evalQ_mul, mono_evalQ_indicator, ih hnd', List.filter_cons]
              by_cases hsub : T ⊆ Finset.univ.filter (fun i : Fin n => a i = true)
              · simp [hsub]; ring
              · simp [hsub]
        rw [hfold Ts (Finset.nodup_toList _)]
        congr 1
        have hflt_card :
            (Ts.filter (fun T => decide (T ⊆ Finset.univ.filter (fun i : Fin n => a i = true)))).length =
            ((Finset.univ.filter (fun i : Fin n => a i = true)).powersetCard m).card := by
          have hnd2 : (Ts.filter (fun T => decide (T ⊆ Finset.univ.filter (fun i : Fin n => a i = true)))).Nodup :=
            (Finset.nodup_toList _).filter _
          rw [← List.toFinset_card_of_nodup hnd2]
          congr 1
          ext T
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_toList,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Ts]
          tauto
        rw [hflt_card, Finset.card_powersetCard, assignWeight_eq_filter_card]
      have hid_eval := QMLPoly.evalQ_eq_of_equiv hR_eq a
      rw [qmlPoly_evalQ_sub, fallingPoly_sumVars_evalQ, QMLPoly.evalQ_const, QMLPoly.evalQ_mul,
        prod_sub_nat_eq_choose_mul_fact] at hid_eval
      change _ = R.evalQ a * (knapsackPoly n b).evalQ a at hid_eval
      rw [QMLPoly.evalQ_add, hsq_eval, QMLPoly.evalQ_mul, QMLPoly.evalQ_scale, QMLPoly.evalQ_const]
      dsimp only [scalePos, cneg]
      have hne : fallingFact b m ≠ 0 := by linarith
      have hid_mul : R.evalQ a * (knapsackPoly n b).evalQ a =
          (Nat.choose (assignWeight a) m : ℚ) * (Nat.factorial m : ℚ) - fallingFact b m := by
        push_cast at hid_eval
        linarith
      rw [show -(1 / -fallingFact b m) * R.evalQ a * (knapsackPoly n b).evalQ a =
        -(1 / -fallingFact b m) * (R.evalQ a * (knapsackPoly n b).evalQ a) by ring, hid_mul]
      field_simp [hne]
      ring
    refine ⟨⟨sqTerms, idealMult, href⟩, ?_⟩
    dsimp only [KnapsackSoSRefutation.degree]
    have hsq_deg : sqTermsDegree sqTerms ≤ 2 * min (k + 1) (n - k) + 2 := by
      rw [sqTermsDegree_le_iff]
      intro t ht
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp ht
      have hTcard : T.card = m := (Finset.mem_filter.mp (Finset.mem_toList.mp hT)).2
      have hmd : (QMLPoly.ofMono (monoOfFinset T) 1).maxDeg ≤ m := by
        refine le_trans (QMLPoly.maxDeg_ofMono_le _ _) ?_
        rw [monoOfFinset_deg, hTcard]
      have hmin : min (k + 1) (n - k) = k + 1 := min_eq_left hside
      dsimp only
      omega
    have hid_deg : (if idealMult.terms = [] then 0 else idealMult.maxDeg + 1) ≤
        2 * min (k + 1) (n - k) + 2 := by
      split_ifs
      · omega
      · have h1 := QMLPoly.maxDeg_scale_le (-(1 / cneg)) R
        have hmin : min (k + 1) (n - k) = k + 1 := min_eq_left hside
        dsimp only [idealMult]
        omega
    exact max_le hsq_deg hid_deg
  · have hside' : n - k < k + 1 := Nat.lt_of_not_ge hside
    let k' := n - k - 1
    let m := n - k + 1
    let b' := knapsackHalfInt k'
    let cneg := -fallingFact b' m
    have hcpos : 0 < cneg := by
      dsimp only [cneg, m, b', k']
      rw [show n - k + 1 = (n - k - 1 + 1) + 1 by omega, fallingFact_succ]
      have h1 : 0 < fallingFact (knapsackHalfInt (n - k - 1)) (n - k - 1 + 1) :=
        fallingFact_halfInt_pos (le_refl _)
      have h2 : knapsackHalfInt (n - k - 1) - ((n - k - 1 + 1 : Nat) : ℚ) = -(1 / 2 : ℚ) := by
        dsimp only [knapsackHalfInt]
        push_cast
        ring
      rw [h2]
      linarith
    let scalePos : ℚ := (Nat.factorial m : ℚ) / cneg
    have hscale_nn : 0 ≤ scalePos :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hcpos)
    let Ts := (Finset.univ.filter (fun T : Finset (Fin n) => T.card = m)).toList
    let sqTerms : List (SoSSquareTerm n) :=
      Ts.map (fun T => ⟨scalePos, hscale_nn, compMonoQMLPoly T⟩)
    obtain ⟨R, hR_deg, hR_eq⟩ :=
      fallingPoly_sub_const_factor (sumCompVarsPoly n) (sumCompVarsPoly_maxDeg_le n) b' m
    let idealMult := R.scale (1 / cneg)
    have href : ((sqTermsPoly sqTerms).add (idealMult.mul (knapsackPoly n b))).Equiv
        (QMLPoly.const n (-1)) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      have hsq_eval : (sqTermsPoly sqTerms).evalQ a =
          scalePos * (Nat.choose (n - assignWeight a) m : ℚ) := by
        dsimp only [sqTermsPoly, sqTerms]
        have hfold : ∀ ts : List (Finset (Fin n)), ts.Nodup →
            ((ts.map (fun T => (⟨scalePos, hscale_nn, compMonoQMLPoly T⟩ : SoSSquareTerm n))).foldr
              (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)).evalQ a =
            scalePos *
              ((ts.filter (fun T =>
                decide (T ⊆ Finset.univ.filter (fun i : Fin n => a i = false)))).length : ℚ) := by
          intro ts hnd
          induction ts with
          | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
          | cons T rest ih =>
              obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
                QMLPoly.evalQ_mul, compMono_evalQ_indicator, ih hnd', List.filter_cons]
              by_cases hsub : T ⊆ Finset.univ.filter (fun i : Fin n => a i = false)
              · simp [hsub]; ring
              · simp [hsub]
        rw [hfold Ts (Finset.nodup_toList _)]
        congr 1
        have hflt_card :
            (Ts.filter (fun T => decide (T ⊆ Finset.univ.filter (fun i : Fin n => a i = false)))).length =
            ((Finset.univ.filter (fun i : Fin n => a i = false)).powersetCard m).card := by
          have hnd2 : (Ts.filter (fun T => decide (T ⊆ Finset.univ.filter (fun i : Fin n => a i = false)))).Nodup :=
            (Finset.nodup_toList _).filter _
          rw [← List.toFinset_card_of_nodup hnd2]
          congr 1
          ext T
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_toList,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Ts]
          tauto
        rw [hflt_card, Finset.card_powersetCard, compWeight_eq_filter_card]
      have hid_eval := QMLPoly.evalQ_eq_of_equiv hR_eq a
      rw [qmlPoly_evalQ_sub, fallingPoly_sumCompVars_evalQ, QMLPoly.evalQ_const, QMLPoly.evalQ_mul,
        qmlPoly_evalQ_sub, sumCompVarsPoly_evalQ, QMLPoly.evalQ_const,
        prod_sub_nat_eq_choose_mul_fact] at hid_eval
      have hkn_rel : ((n : ℚ) - (assignWeight a : ℚ)) - b' = -(knapsackPoly n b).evalQ a := by
        rw [knapsackPoly_evalQ]
        dsimp only [b', k', b, knapsackHalfInt]
        have hkn : ((n - k - 1 : Nat) : ℚ) = (n : ℚ) - (k : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          ring
        rw [hkn]
        ring
      rw [hkn_rel] at hid_eval
      rw [QMLPoly.evalQ_add, hsq_eval, QMLPoly.evalQ_mul, QMLPoly.evalQ_scale, QMLPoly.evalQ_const]
      dsimp only [scalePos, cneg]
      have hne : fallingFact b' m ≠ 0 := by linarith
      have hid_mul : R.evalQ a * (knapsackPoly n b).evalQ a =
          fallingFact b' m - (Nat.choose (n - assignWeight a) m : ℚ) * (Nat.factorial m : ℚ) := by
        push_cast at hid_eval
        linarith
      rw [show 1 / -fallingFact b' m * R.evalQ a * (knapsackPoly n b).evalQ a =
        1 / -fallingFact b' m * (R.evalQ a * (knapsackPoly n b).evalQ a) by ring, hid_mul]
      field_simp [hne]
      ring
    refine ⟨⟨sqTerms, idealMult, href⟩, ?_⟩
    dsimp only [KnapsackSoSRefutation.degree]
    have hsq_deg : sqTermsDegree sqTerms ≤ 2 * min (k + 1) (n - k) + 2 := by
      rw [sqTermsDegree_le_iff]
      intro t ht
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp ht
      have hTcard : T.card = m := (Finset.mem_filter.mp (Finset.mem_toList.mp hT)).2
      have hmd : (compMonoQMLPoly T).maxDeg ≤ m := by
        refine le_trans (compMonoQMLPoly_maxDeg_le T) (le_of_eq hTcard)
      have hmin : min (k + 1) (n - k) = n - k := min_eq_right (le_of_lt hside')
      dsimp only
      omega
    have hid_deg : (if idealMult.terms = [] then 0 else idealMult.maxDeg + 1) ≤
        2 * min (k + 1) (n - k) + 2 := by
      split_ifs
      · omega
      · have h1 := QMLPoly.maxDeg_scale_le (1 / cneg) R
        have hmin : min (k + 1) (n - k) = n - k := min_eq_right (le_of_lt hside')
        dsimp only [idealMult]
        omega
    exact max_le hsq_deg hid_deg

end PNP.GrigorievKnapsackSoSLowerBound
