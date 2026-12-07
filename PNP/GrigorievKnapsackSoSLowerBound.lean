/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KnapsackSymmetricPseudoExpCore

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
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Syntactic degree of `polyOfHomog s f` is at most `s`. -/
theorem polyOfHomog_maxDeg_le {n s : Nat} (f : Finset (Fin n) → ℚ) :
    (polyOfHomog s f).maxDeg ≤ s :=
  polyOfFinsetFn_maxDeg_le _ f fun _ hS => (Finset.mem_filter.mp hS).2.le

private theorem qmlPoly_maxDeg_zero (n : Nat) : (QMLPoly.zero n).maxDeg = 0 := by
  simp [QMLPoly.maxDeg, QMLPoly.zero]

private theorem qmlPoly_zero_mul_equiv {n : Nat} (p : QMLPoly n) :
    ((QMLPoly.zero n).mul p).Equiv (QMLPoly.zero n) :=
  qmlPoly_equiv_of_forall_eval fun a => by
    rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_zero, zero_mul]

private theorem qmlPoly_mul_zero_equiv {n : Nat} (p : QMLPoly n) :
    (p.mul (QMLPoly.zero n)).Equiv (QMLPoly.zero n) :=
  qmlPoly_equiv_of_forall_eval fun a => by
    rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_zero, mul_zero]

private noncomputable def sumHomog {n : Nat} (F : Nat → Finset (Fin n) → ℚ) (xs : List Nat) :
    QMLPoly n :=
  xs.foldr (fun s acc => (polyOfHomog s (F s)).add acc) (QMLPoly.zero n)

private theorem sumHomog_coeff {n : Nat} (F : Nat → Finset (Fin n) → ℚ) (xs : List Nat)
    (hnd : xs.Nodup) (T : Finset (Fin n)) :
    (sumHomog F xs).coeff (monoOfFinset T) = if T.card ∈ xs then F T.card T else 0 := by
  induction xs with
  | nil => simp [sumHomog, QMLPoly.zero, QMLPoly.coeff]
  | cons x rest ih =>
      obtain ⟨hx, hr⟩ := List.nodup_cons.mp hnd
      simp only [sumHomog, List.foldr_cons, QMLPoly.coeff_add, polyOfHomog_coeff, List.mem_cons]
      dsimp only [sumHomog] at ih
      rw [ih hr]
      by_cases hcard : T.card = x
      · subst hcard
        simp only [↓reduceIte, hx, true_or]
        rw [add_zero]
      · simp only [hcard, ↓reduceIte, false_or, zero_add]

private theorem sumHomog_evalQ {n : Nat} (F : Nat → Finset (Fin n) → ℚ) (xs : List Nat)
    (hnd : xs.Nodup) (a : Assignment n) :
    (sumHomog F xs).evalQ a = ∑ t ∈ xs.toFinset, (polyOfHomog t (F t)).evalQ a := by
  induction xs with
  | nil => simp [sumHomog, QMLPoly.evalQ_zero]
  | cons t rest ih =>
      obtain ⟨ht, hnd'⟩ := List.nodup_cons.mp hnd
      dsimp only [sumHomog] at ih ⊢
      rw [List.foldr_cons, List.toFinset_cons,
        Finset.sum_insert (fun h => ht (List.mem_toFinset.mp h)), QMLPoly.evalQ_add, ih hnd']

private theorem sumHomog_maxDeg_le {n d : Nat} (F : Nat → Finset (Fin n) → ℚ) (xs : List Nat)
    (hxs : ∀ t ∈ xs, t ≤ d) : (sumHomog F xs).maxDeg ≤ d := by
  induction xs with
  | nil => simp [sumHomog]
  | cons t rest ih =>
      simp only [sumHomog, List.foldr_cons]
      exact le_trans (QMLPoly.maxDeg_add_le _ _)
        (max_le (le_trans (polyOfHomog_maxDeg_le _) (hxs t List.mem_cons_self))
          (ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)))

private theorem sumHomog_add_evalQ {n : Nat} (H₁ H₂ : Nat → Finset (Fin n) → ℚ) (xs : List Nat)
    (a : Assignment n) :
    (sumHomog (fun t S => H₁ t S + H₂ t S) xs).evalQ a =
      (sumHomog H₁ xs).evalQ a + (sumHomog H₂ xs).evalQ a := by
  induction xs with
  | nil => simp [sumHomog, QMLPoly.evalQ_zero]
  | cons t rest ih =>
      dsimp only [sumHomog] at ih ⊢
      rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
        QMLPoly.evalQ_add, ih]
      have hp : (polyOfHomog t (fun S => H₁ t S + H₂ t S)).evalQ a =
          (polyOfHomog t (H₁ t)).evalQ a + (polyOfHomog t (H₂ t)).evalQ a := by
        dsimp only [polyOfHomog]
        rw [QMLPoly.evalQ_eq_evalLinearQ, evalLinearQ_eq_finset_sum,
          QMLPoly.evalQ_eq_evalLinearQ, evalLinearQ_eq_finset_sum,
          QMLPoly.evalQ_eq_evalLinearQ, evalLinearQ_eq_finset_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [polyOfFinsetFn_coeff, polyOfFinsetFn_coeff, polyOfFinsetFn_coeff]
        by_cases hS : S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = t)
        · simp only [hS, ↓reduceIte, add_mul]
        · simp only [hS, ↓reduceIte, zero_mul, add_zero]
      rw [hp, add_add_add_comm]

/-- Any polynomial `q` of syntactic degree `≤ d` is multilinearly equivalent to the sum of its
homogeneous parts over `0 ≤ s ≤ d`. -/
theorem poly_equiv_sum_polyOfHomog {n d : Nat} (q : QMLPoly n) (hq : q.maxDeg ≤ d) :
    q.Equiv ((List.range (d + 1)).foldr
      (fun s acc => (polyOfHomog s (fun S => q.coeff (monoOfFinset S))).add acc)
      (QMLPoly.zero n)) := by
  intro m
  rw [← monoOfFinset_toFinset m]
  let S := monoToFinset m
  change q.coeff (monoOfFinset S) =
    (sumHomog (fun _ U => q.coeff (monoOfFinset U)) (List.range (d + 1))).coeff (monoOfFinset S)
  rw [sumHomog_coeff _ _ List.nodup_range S]
  by_cases hc : q.coeff (monoOfFinset S) = 0
  · simp only [hc, ite_self]
  · have hdeg := QMLPoly.deg_le_maxDeg_of_coeff_ne_zero (p := q) (m := monoOfFinset S) hc
    rw [monoOfFinset_deg] at hdeg
    have hmem : S.card ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
    simp only [hmem, ↓reduceIte]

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

private theorem isHarmonic_const_zero (n t : Nat) : IsHarmonic n t (fun _ => 0) := by
  by_cases ht : t = 0
  · exact Or.inl ht
  · exact Or.inr fun _ _ => Finset.sum_eq_zero fun _ _ => rfl

/-- Exact Johnson up/down commutation identity on degree-`s` functions (`R.card = s`):
`downOp (upOp g) R - upOp (downOp g) R = (n - 2 * s) * g R`. -/
theorem downOp_upOp_comm {n s : Nat} (g : Finset (Fin n) → ℚ) (R : Finset (Fin n))
    (hR : R.card = s) :
    downOp (upOp g) R - upOp (downOp g) R = ((n : ℚ) - 2 * (s : ℚ)) * g R := by
  dsimp only [downOp, upOp]
  have h1 :
      (∑ i ∈ Finset.univ \ R, ∑ j ∈ insert i R, g ((insert i R).erase j)) =
        (∑ _i ∈ Finset.univ \ R, g R) +
          ∑ i ∈ Finset.univ \ R, ∑ j ∈ R, g ((insert i R).erase j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiR : i ∉ R := (Finset.mem_sdiff.mp hi).2
    rw [Finset.sum_insert hiR, Finset.erase_insert hiR]
  have h2 :
      (∑ j ∈ R, ∑ i ∈ Finset.univ \ (R.erase j), g (insert i (R.erase j))) =
        (∑ _j ∈ R, g R) +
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
    have hj_not : j ∉ Finset.univ \ R := fun h => (Finset.mem_sdiff.mp h).2 hj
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
    exact le_trans (Finset.card_le_univ R) (le_of_eq (Fintype.card_fin n))
  rw [h1, h2, hswap, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard1, hR,
    Nat.cast_sub hle, add_sub_add_right_eq_sub, ← sub_mul, sub_sub, ← two_mul]

private theorem downOp_iterate_upOp_step_arith (t j'' n : Nat) :
    ((n : ℚ) - 2 * ((t + (j'' + 1) : Nat) : ℚ)) +
        ((j'' + 1 : Nat) : ℚ) * ((n : ℚ) - 2 * (t : ℚ) - ((j'' + 1 : Nat) : ℚ) + 1) =
      ((j'' + 2 : Nat) : ℚ) * ((n : ℚ) - 2 * (t : ℚ) - ((j'' + 2 : Nat) : ℚ) + 1) := by
  push_cast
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
          simp only [Function.iterate_zero, id_eq] at hcomm hcard ⊢
          have hdh : upOp (downOp h) S = 0 := by
            rcases hh with rfl | hh
            · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
              simp only [upOp, hS0, Finset.sum_empty]
            · refine Finset.sum_eq_zero fun i hi => ?_
              exact hh (S.erase i) (by rw [Finset.card_erase_of_mem hi, hcard]; omega)
          rw [hdh, sub_zero] at hcomm
          rw [hcomm, show t + (0 + 1) - 1 = t by omega, show (0 + 1 : Nat) - 1 = 0 by rfl]
          simp only [Function.iterate_zero, id_eq]
          push_cast
          rw [one_mul, sub_add_cancel]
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
          have hEq := eq_add_of_sub_eq hcomm
          rw [hEq, ← add_mul, show t + (j'' + 1 + 1) - 1 = t + (j'' + 1) by omega,
            Nat.succ_sub_one]
          rw [downOp_iterate_upOp_step_arith t j'' n]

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
  by_cases h : i ∈ S <;> simp [toggleElem, h]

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
    simp only [hi, ↓reduceIte, hnot, not_true_eq_false]
  · have hmem : i ∈ insert i R := Finset.mem_insert_self i R
    simp only [hi, ↓reduceIte, not_false_eq_true, hmem]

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
    by_cases hS : S.card = s
    · simp only [hS, ↓reduceIte]
    · simp only [hS, ↓reduceIte, zero_mul]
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
  simp only [monoEvalQ, Monomial.eval, hvs _ ((mem_monoOfFinset_vars R i).mpr hi), Bool.false_eq_true,
    ↓reduceIte]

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
        rw [List.filter_cons, List.toFinset_cons, Finset.sum_insert (fun h => hx (List.mem_toFinset.mp h))]
        cases hax : a x
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ih hr]
        · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, ih hr, add_comm]
  rw [hgen (List.finRange n) (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext v; simp only [List.mem_toFinset, List.mem_finRange, Finset.mem_univ]
  rw [hfin]

private theorem polyOfHomog_upOp_expand {n s : Nat} (g : Finset (Fin n) → ℚ) (a : Assignment n) :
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
      · simp only [hS, ↓reduceIte, ite_self, Finset.sum_const_zero]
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
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        rw [hflt]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hni : i ∉ R := (Finset.mem_sdiff.mp hi).2
        rw [Finset.card_insert_of_notMem hni, Finset.erase_insert hni]
      rw [hstep]
      by_cases hR : R.card = s
      · simp only [hR, ↓reduceIte, Finset.mul_sum]
      · have hR1 : R.card + 1 ≠ s + 1 := by omega
        simp only [hR, ↓reduceIte]
        symm
        exact Finset.sum_eq_zero fun _ _ => by simp only [hR1, ↓reduceIte]
    rw [hmove, Finset.sum_comm]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun i _ => sum_mem_eq_sum_not_mem i _

private theorem monoEvalQ_diff_sum_eq {n s : Nat} (R : Finset (Fin n)) (hRcard : R.card = s)
    (a : Assignment n) :
    (∑ i ∈ Finset.univ \ R, monoEvalQ (monoOfFinset (insert i R)) a) =
      ((assignWeight a : ℚ) - (s : ℚ)) * monoEvalQ (monoOfFinset R) a := by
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
      · rw [monoEvalQ_ofFinset_eq_zero_of_false hi hai, mul_zero]
      · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hRcard]
  have hfull :
      (∑ i ∈ Finset.univ \ R, monoEvalQ (monoOfFinset (insert i R)) a) +
        (s : ℚ) * monoEvalQ (monoOfFinset R) a =
      (assignWeight a : ℚ) * monoEvalQ (monoOfFinset R) a := by
    rw [Finset.sum_congr rfl (fun i _ => hmul_var i), ← hsum_R]
    have hpart := Finset.sum_sdiff (Finset.subset_univ R)
      (f := fun x : Fin n => (if a x then (1 : ℚ) else 0) * monoEvalQ (monoOfFinset R) a)
    rw [hpart, ← Finset.sum_mul, assignWeight_eq_finset_sum]
  rw [eq_sub_of_add_eq hfull, ← sub_mul]

/-- Raising `upOp g` on degree `s` agrees modulo `knapsackPoly n b` with `(b - s) * g`:
`polyOfHomog (s + 1) (upOp g) ≡ (polyOfHomog s g).scale (b - s) + (polyOfHomog s g).mul (knapsackPoly n b)`. -/
theorem polyOfHomog_upOp_equiv {n s : Nat} (b : ℚ) (g : Finset (Fin n) → ℚ) :
    (polyOfHomog (s + 1) (upOp g)).Equiv
      (((polyOfHomog s g).scale (b - (s : ℚ))).add ((polyOfHomog s g).mul (knapsackPoly n b))) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, knapsackPoly_evalQ,
    polyOfHomog_evalQ (upOp g) a, polyOfHomog_evalQ g a, polyOfHomog_upOp_expand g a]
  have hvar_sum : ∀ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = s),
      g R * (∑ i ∈ Finset.univ \ R, monoEvalQ (monoOfFinset (insert i R)) a) =
        ((b - (s : ℚ)) + ((assignWeight a : ℚ) - b)) * (g R * monoEvalQ (monoOfFinset R) a) := by
    intro R hR
    rw [monoEvalQ_diff_sum_eq R (Finset.mem_filter.mp hR).2 a]
    have hsplit : b - (s : ℚ) + ((assignWeight a : ℚ) - b) = (assignWeight a : ℚ) - (s : ℚ) := by
      rw [add_comm (b - (s : ℚ)), sub_add_sub_cancel]
    rw [hsplit, ← mul_assoc, mul_comm (g R), mul_assoc]
  rw [Finset.sum_congr rfl hvar_sum, ← Finset.mul_sum, add_mul, mul_comm ((assignWeight a : ℚ) - b)]

private theorem fallingFact_succ_add (b : ℚ) (t j' : Nat) :
    fallingFact (b - (t : ℚ)) (j' + 1) =
      fallingFact (b - (t : ℚ)) j' * (b - ((t + j' : Nat) : ℚ)) := by
  rw [fallingFact_succ, Nat.cast_add, sub_add_eq_sub_sub]

private theorem iter_up_step_arith (c f e k p : ℚ) :
    c * f * p + c * (e * k) + (f * p + e * k) * k =
      f * c * p + (c * e + (f * p + e * k)) * k := by ring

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
      · simp only [qmlPoly_maxDeg_zero, Nat.zero_le]
      · refine qmlPoly_equiv_of_forall_eval fun a => ?_
        rw [Nat.add_zero, Function.iterate_zero, id_eq, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_mul, fallingFact_zero, one_mul, QMLPoly.evalQ_zero, zero_mul, add_zero]
  | succ j' ih =>
      obtain ⟨err', _, herr'_deg, heq'⟩ := ih
      let stepPoly := polyOfHomog (t + j') (upOp^[j'] h)
      have hstep := polyOfHomog_upOp_equiv (s := t + j') b (upOp^[j'] h)
      let c := b - ((t + j' : Nat) : ℚ)
      refine ⟨(err'.scale c).add stepPoly, fun h0 => by omega, ?_, ?_⟩
      · have hdeg1 : (err'.scale c).maxDeg ≤ t + j' :=
          le_trans (QMLPoly.maxDeg_scale_le c err') (by omega)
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
        rw [h1, h2, fallingFact_succ_add]
        dsimp only [c, stepPoly]
        rw [mul_add, ← mul_assoc c]
        exact iter_up_step_arith _ _ _ _ _

private theorem upOp_iterate_scale {n : Nat} (k : Nat) (c : ℚ) (f : Finset (Fin n) → ℚ) :
    ∀ T : Finset (Fin n), (upOp^[k] (fun U => c * f U)) T = c * (upOp^[k] f) T := by
  induction k with
  | zero => intro T; rfl
  | succ k' ihk =>
      intro T
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [upOp]
      rw [Finset.sum_congr rfl (fun i _ => ihk _), ← Finset.mul_sum]

private theorem homog_denom_ne_zero (n r' t : Nat) (hr : 2 * (r' + 1) ≤ n) (ht : t ≤ r') :
    (((r' - t + 1 : Nat) : ℚ) * ((n : ℚ) - 2 * (t : ℚ) - ((r' - t : Nat) : ℚ))) ≠ 0 := by
  have h1 : (((r' - t + 1 : Nat) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_lt : 2 * t + (r' - t) < n := by omega
  have hcast : ((2 * t + (r' - t) : Nat) : ℚ) < (n : ℚ) := Nat.cast_lt.mpr h2_lt
  push_cast at hcast
  have h2 : (n : ℚ) - 2 * (t : ℚ) - ((r' - t : Nat) : ℚ) ≠ 0 := by
    rw [sub_sub]
    exact sub_ne_zero.mpr (ne_of_gt hcast)
  exact mul_ne_zero h1 h2

private theorem homog_denom_eq (n r' j : Nat) (hj : j ≤ r') :
    ((j + 1 : Nat) : ℚ) * ((n : ℚ) - 2 * ((r' - j : Nat) : ℚ) - ((j + 1 : Nat) : ℚ) + 1) =
      ((r' - (r' - j) + 1 : Nat) : ℚ) *
        ((n : ℚ) - 2 * ((r' - j : Nat) : ℚ) - ((r' - (r' - j) : Nat) : ℚ)) := by
  rw [show r' - (r' - j) = j by omega]
  push_cast
  rw [sub_add_eq_sub_sub, sub_add_cancel]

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
        · subst ht; exact isHarmonic_zero n v
        · simp only [ht, ↓reduceIte]; exact isHarmonic_const_zero n t
      · simp only [Nat.zero_add, Finset.sum_range_one, Function.iterate_zero, id_eq, Nat.sub_zero,
          ↓reduceIte]
  | succ r' ih =>
      intro hr v
      obtain ⟨A, hA_harm, hA_eq⟩ := ih (by omega) (downOp v)
      let cden : Nat → ℚ := fun t =>
        (((r' - t + 1 : Nat) : ℚ) * ((n : ℚ) - 2 * (t : ℚ) - ((r' - t : Nat) : ℚ)))
      let Hlow : Nat → Finset (Fin n) → ℚ := fun t S => (1 / cden t) * A t S
      let Htop : Finset (Fin n) → ℚ := fun S =>
        v S - ∑ j ∈ Finset.range (r' + 1), (upOp^[j + 1] (Hlow (r' - j))) S
      let H : Nat → Finset (Fin n) → ℚ := fun t => if t = r' + 1 then Htop else Hlow t
      refine ⟨H, fun t ht => ?_, fun S _ => ?_⟩
      · by_cases htop : t = r' + 1
        · subst htop
          simp only [H, ↓reduceIte]
          refine Or.inr fun R hR => ?_
          dsimp only [Htop]
          rw [downOp_sub, downOp_sum, hA_eq R (by omega)]
          have hmatch :
              (∑ j ∈ Finset.range (r' + 1), downOp (upOp^[j + 1] (Hlow (r' - j))) R) =
              ∑ j ∈ Finset.range (r' + 1), (upOp^[j] (A (r' - j))) R := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjle : j ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hharm := (hA_harm (r' - j) (by omega)).scale (1 / cden (r' - j))
            have hdown := downOp_iterate_upOp_of_harmonic hharm (j + 1) R (by omega) (by omega)
              (by omega)
            change downOp (upOp^[j + 1] (fun U => (1 / cden (r' - j)) * A (r' - j) U)) R = _
            rw [hdown]
            simp only [Nat.succ_sub_one, upOp_iterate_scale]
            have hne := homog_denom_ne_zero n r' (r' - j) hr (Nat.sub_le r' j)
            change _ * (_ * _) = _
            rw [homog_denom_eq n r' j hjle, ← mul_assoc, one_div, mul_inv_cancel₀ hne, one_mul]
          rw [hmatch, sub_self]
        · simp only [H, htop, ↓reduceIte]
          exact (hA_harm t (by omega)).scale (1 / cden t)
      · rw [Finset.sum_range_succ']
        simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
        have htop_eq : H (r' + 1) S = Htop S := by simp only [H, ↓reduceIte]
        have hrest_eq :
            (∑ j ∈ Finset.range (r' + 1), (upOp^[j + 1] (H (r' + 1 - (j + 1)))) S) =
            ∑ j ∈ Finset.range (r' + 1), (upOp^[j + 1] (Hlow (r' - j))) S := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hne : r' - j ≠ r' + 1 := by omega
          rw [show r' + 1 - (j + 1) = r' - j by omega]
          simp only [H, hne, ↓reduceIte]
        rw [htop_eq, hrest_eq]
        dsimp only [Htop]
        rw [add_comm, sub_add_cancel]

private theorem list_range_map_sum (f : Nat → ℚ) (m : Nat) :
    ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.range_zero,
      Finset.sum_empty]
  | succ m' ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih, Finset.sum_range_succ]

private theorem polyOfHomog_knapsack_decomp_step {n d r : Nat} (b : ℚ) (hd : 2 * d ≤ n)
    (hr : r ≤ d) (v : Finset (Fin n) → ℚ) :
    ∃ (Hr : Nat → Finset (Fin n) → ℚ) (errr : QMLPoly n),
      (∀ t ≤ d, IsHarmonic n t (Hr t)) ∧
      (r = 0 → errr = QMLPoly.zero n) ∧
      errr.maxDeg ≤ r - 1 ∧
      (polyOfHomog r v).Equiv
        ((sumHomog Hr (List.range (d + 1))).add (errr.mul (knapsackPoly n b))) := by
  obtain ⟨Hr0, hHr0_harm, hHr0_eq⟩ := homog_harmonic_decomp r (by omega) v
  have hbuild : ∀ (xs : List Nat), (∀ j ∈ xs, j ≤ r) →
      ∃ errx : QMLPoly n,
        ((∀ j ∈ xs, j = 0) → errx = QMLPoly.zero n) ∧
        errx.maxDeg ≤ r - 1 ∧
        ∀ a : Assignment n,
          ((xs.map fun j => (polyOfHomog r (upOp^[j] (Hr0 (r - j)))).evalQ a)).sum =
            ((xs.map fun j => fallingFact (b - ((r - j : Nat) : ℚ)) j *
              (polyOfHomog (r - j) (Hr0 (r - j))).evalQ a)).sum +
              errx.evalQ a * (knapsackPoly n b).evalQ a := by
    intro xs hxs
    induction xs with
    | nil =>
        refine ⟨QMLPoly.zero n, fun _ => rfl, by simp only [qmlPoly_maxDeg_zero, Nat.zero_le],
          fun a => by simp only [List.map_nil, List.sum_nil, QMLPoly.evalQ_zero, zero_mul, add_zero]⟩
    | cons j rest ih =>
        have hj : j ≤ r := hxs j List.mem_cons_self
        obtain ⟨errj, hj0, hj_deg, hjeq⟩ :=
          polyOfHomog_iterate_upOp_equiv (t := r - j) b (Hr0 (r - j)) j
        rw [show r - j + j = r by omega] at hjeq hj_deg
        obtain ⟨err_rest, hr_all0, hr_deg, hr_eval⟩ :=
          ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
        refine ⟨errj.add err_rest, ?_, ?_, fun a => ?_⟩
        · intro hall
          have hjz := hj0 (hall j List.mem_cons_self)
          have hrz := hr_all0 fun y hy => hall y (List.mem_cons_of_mem _ hy)
          rw [hjz, hrz]
          rfl
        · exact le_trans (QMLPoly.maxDeg_add_le _ _) (max_le hj_deg hr_deg)
        · have he := QMLPoly.evalQ_eq_of_equiv hjeq a
          rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul] at he
          have hre := hr_eval a
          simp only [List.map_cons, List.sum_cons, QMLPoly.evalQ_add, add_mul]
          rw [he, hre, add_add_add_comm]
  obtain ⟨errr, herr_z_fn, herr_deg, herr_eval⟩ :=
    hbuild (List.range (r + 1)) fun j hj => Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  let Hr : Nat → Finset (Fin n) → ℚ := fun t S =>
    if ht : t ≤ r then fallingFact (b - (t : ℚ)) (r - t) * Hr0 t S else 0
  refine ⟨Hr, errr, fun t _ => ?_, fun hr0 => ?_, herr_deg, ?_⟩
  · by_cases ht : t ≤ r
    · simp only [Hr, ht, ↓reduceDIte]
      exact (hHr0_harm t ht).scale _
    · simp only [Hr, ht, ↓reduceDIte]
      exact isHarmonic_const_zero n t
  · subst hr0
    exact herr_z_fn fun j hj => Nat.lt_one_iff.mp (List.mem_range.mp hj)
  · refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [polyOfHomog_evalQ v a]
    have hv_split :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
          v S * monoEvalQ (monoOfFinset S) a) =
        ((List.range (r + 1)).map fun j =>
          (polyOfHomog r (upOp^[j] (Hr0 (r - j)))).evalQ a).sum := by
      have h1 : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
          v S * monoEvalQ (monoOfFinset S) a =
            ∑ j ∈ Finset.range (r + 1),
              (upOp^[j] (Hr0 (r - j))) S * monoEvalQ (monoOfFinset S) a := by
        intro S hS
        rw [hHr0_eq S (Finset.mem_filter.mp hS).2, Finset.sum_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, list_range_map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [polyOfHomog_evalQ]
    rw [hv_split, herr_eval a, QMLPoly.evalQ_add, QMLPoly.evalQ_mul,
      sumHomog_evalQ Hr (List.range (d + 1)) List.nodup_range a, List.toFinset_range]
    congr 1
    have hsplit_d :
        (∑ t ∈ Finset.range (d + 1), (polyOfHomog t (Hr t)).evalQ a) =
        ∑ t ∈ Finset.range (r + 1), (polyOfHomog t (Hr t)).evalQ a := by
      have hsub : Finset.range (r + 1) ⊆ Finset.range (d + 1) :=
        fun x hx => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.succ_le_succ hr))
      rw [← Finset.sum_sdiff hsub]
      have hz : ∑ t ∈ Finset.range (d + 1) \ Finset.range (r + 1),
          (polyOfHomog t (Hr t)).evalQ a = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hnt : ¬ (t ≤ r) := by
          simp only [Finset.mem_sdiff, Finset.mem_range] at ht
          omega
        rw [polyOfHomog_evalQ]
        exact Finset.sum_eq_zero fun S _ => by simp only [Hr, hnt, ↓reduceDIte, zero_mul]
      rw [hz, zero_add]
    rw [hsplit_d, list_range_map_sum]
    refine Finset.sum_bij (fun j _ => r - j)
      (fun j hj => Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ heq => by simp only [Finset.mem_range] at hj₁ hj₂; omega)
      (fun t ht => ⟨r - t, Finset.mem_range.mpr (by simp only [Finset.mem_range] at ht; omega),
        by simp only [Finset.mem_range] at ht; omega⟩)
      (fun j hj => ?_)
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hrj_le : r - j ≤ r := Nat.sub_le r j
    rw [polyOfHomog_evalQ, polyOfHomog_evalQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Hr, hrj_le, ↓reduceDIte, show r - (r - j) = j by omega, mul_assoc]

private theorem fold_polyOfHomog_knapsack_decomp {n d : Nat} (b : ℚ) (hd : 2 * d ≤ n)
    (q : QMLPoly n) :
    ∀ (xs : List Nat), (∀ r ∈ xs, r ≤ d) →
      ∃ (H : Nat → Finset (Fin n) → ℚ) (err : QMLPoly n),
        (∀ t ≤ d, IsHarmonic n t (H t)) ∧
        (d = 0 → err = QMLPoly.zero n) ∧
        err.maxDeg ≤ d - 1 ∧
        (sumHomog (fun _ S => q.coeff (monoOfFinset S)) xs).Equiv
          ((sumHomog H (List.range (d + 1))).add (err.mul (knapsackPoly n b))) := by
  intro xs hxs
  induction xs with
  | nil =>
      refine ⟨fun _ _ => 0, QMLPoly.zero n, fun t _ => isHarmonic_const_zero n t, fun _ => rfl,
        by simp only [qmlPoly_maxDeg_zero, Nat.zero_le], ?_⟩
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      rw [sumHomog, List.foldr_nil, QMLPoly.evalQ_zero, QMLPoly.evalQ_add, QMLPoly.evalQ_mul,
        QMLPoly.evalQ_zero, zero_mul, add_zero, sumHomog_evalQ _ _ List.nodup_range a]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [polyOfHomog_evalQ]
      exact Finset.sum_eq_zero fun S _ => zero_mul _
  | cons r rest ih =>
      have hr : r ≤ d := hxs r List.mem_cons_self
      obtain ⟨Hr, errr, hHr_harm, herrr_0, herrr_deg, heqr⟩ :=
        polyOfHomog_knapsack_decomp_step b hd hr (fun S => q.coeff (monoOfFinset S))
      obtain ⟨Hs, errs, hHs_harm, herrs_0, herrs_deg, heqs⟩ :=
        ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      refine ⟨fun t S => Hr t S + Hs t S, errr.add errs, fun t ht => ?_, fun hd0 => ?_, ?_, ?_⟩
      · exact (hHr_harm t ht).add (hHs_harm t ht)
      · subst hd0
        rw [herrr_0 (by omega), herrs_0 rfl]
        rfl
      · exact le_trans (QMLPoly.maxDeg_add_le errr errs)
          (max_le (le_trans herrr_deg (Nat.sub_le_sub_right hr 1)) herrs_deg)
      · refine qmlPoly_equiv_of_forall_eval fun a => ?_
        rw [sumHomog, List.foldr_cons]
        change ((polyOfHomog r fun S => q.coeff (monoOfFinset S)).add
          (sumHomog (fun _ S => q.coeff (monoOfFinset S)) rest)).evalQ a = _
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_eq_of_equiv heqr a, QMLPoly.evalQ_eq_of_equiv heqs a]
        simp only [QMLPoly.evalQ_add, QMLPoly.evalQ_mul]
        rw [sumHomog_add_evalQ Hr Hs (List.range (d + 1)) a, add_mul]
        rw [add_add_add_comm]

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
  obtain ⟨H, err, hH, herr0, herrdeg, heq⟩ :=
    fold_polyOfHomog_knapsack_decomp b hd q (List.range (d + 1))
      fun r hr => Nat.lt_succ_iff.mp (List.mem_range.mp hr)
  exact ⟨H, err, hH, herr0, herrdeg, (poly_equiv_sum_polyOfHomog q hq).trans heq⟩

/-! ## Section 3: Möbius Inversion, Harmonic Orthogonality & Grigoriev–Laurent Positivity -/

private theorem finset_powerset_neg_one_sum {n : Nat} (S : Finset (Fin n)) :
    (∑ W ∈ S.powerset, (-1 : ℚ) ^ W.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      ↓reduceIte]
  | @insert a s ha ih =>
      rw [Finset.powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hTs hTim
        obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hTim
        exact ha (Finset.mem_powerset.mp hTs (Finset.mem_insert_self a W))
      rw [Finset.sum_union hdisj, Finset.sum_image (fun W₁ hW₁ W₂ hW₂ heq => by
        have h1 : a ∉ W₁ := fun h => ha (Finset.mem_powerset.mp hW₁ h)
        have h2 : a ∉ W₂ := fun h => ha (Finset.mem_powerset.mp hW₂ h)
        have he := congrArg (fun X => X.erase a) heq
        simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using he)]
      have himg : (∑ W ∈ s.powerset, (-1 : ℚ) ^ (insert a W).card) =
          -(∑ W ∈ s.powerset, (-1 : ℚ) ^ W.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun W hW => ?_
        have haW : a ∉ W := fun h => ha (Finset.mem_powerset.mp hW h)
        rw [Finset.card_insert_of_notMem haW, pow_succ', neg_one_mul]
      rw [himg, add_neg_cancel]
      simp only [Finset.insert_ne_empty, ↓reduceIte]

/-- Möbius coefficient `∑_{V ⊆ U} (-1)^{|U| - |V|} G(V)` on `Finset (Fin n)`. -/
def mobiusCoeff {n : Nat} (G : Finset (Fin n) → ℚ) (U : Finset (Fin n)) : ℚ :=
  ∑ V ∈ U.powerset, (-1 : ℚ) ^ (U.card - V.card) * G V

private theorem mobius_kernel_indicator {n : Nat} {A V : Finset (Fin n)} (hVA : V ⊆ A) :
    (∑ U ∈ A.powerset.filter (fun U => V ⊆ U), (-1 : ℚ) ^ (U.card - V.card)) =
      if V = A then 1 else 0 := by
  have hbij :
      (∑ U ∈ A.powerset.filter (fun U => V ⊆ U), (-1 : ℚ) ^ (U.card - V.card)) =
      ∑ W ∈ (A \ V).powerset, (-1 : ℚ) ^ W.card := by
    refine Finset.sum_bij (fun U _ => U \ V) ?_ ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
      exact Finset.sdiff_subset_sdiff hU.1 (Finset.Subset.refl V)
    · intro U₁ hU₁ U₂ hU₂ heq
      simp only [Finset.mem_filter, Finset.mem_powerset] at hU₁ hU₂
      rw [← Finset.sdiff_union_of_subset hU₁.2, ← Finset.sdiff_union_of_subset hU₂.2, heq]
    · intro W hW
      have hWsub : W ⊆ A \ V := Finset.mem_powerset.mp hW
      refine ⟨W ∪ V, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset (hWsub.trans Finset.sdiff_subset) hVA, Finset.subset_union_right⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun h => h.1.elim id (fun hxV => False.elim (h.2 hxV)),
          fun hxW => ⟨Or.inl hxW, (Finset.mem_sdiff.mp (hWsub hxW)).2⟩⟩
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powerset] at hU
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU.2]
  rw [hbij, finset_powerset_neg_one_sum]
  by_cases hAV : A \ V = ∅
  · have heq : V = A := Finset.Subset.antisymm hVA (Finset.sdiff_eq_empty_iff_subset.mp hAV)
    simp only [heq, Finset.sdiff_self, ↓reduceIte]
  · have hne : V ≠ A := fun h => hAV (h ▸ Finset.sdiff_self V)
    simp only [hAV, hne, ↓reduceIte]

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
    by_cases hVU : V ⊆ U
    · simp only [hVU, ↓reduceIte, mul_comm]
    · simp only [hVU, ↓reduceIte, mul_zero]
  rw [hexp]
  have hsingle :
      (∑ V ∈ A.powerset, G V *
        (∑ U ∈ A.powerset.filter (fun U => V ⊆ U), (-1 : ℚ) ^ (U.card - V.card))) =
      ∑ V ∈ A.powerset, if V = A then G A else 0 := by
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [mobius_kernel_indicator (Finset.mem_powerset.mp hV)]
    by_cases hVA : V = A
    · subst hVA; simp only [↓reduceIte, mul_one]
    · simp only [hVA, ↓reduceIte, mul_zero]
  rw [hsingle, Finset.sum_ite_eq']
  simp only [Finset.mem_powerset, Finset.Subset.rfl, ↓reduceIte]

private theorem harmonic_subset_lhs_eq {n t : Nat} (h : Finset (Fin n) → ℚ) (U : Finset (Fin n)) :
    ((t - U.card : Nat) : ℚ) *
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ U ⊆ T), h T) =
      ∑ i : Fin n, ∑ T : Finset (Fin n),
        if i ∈ T then (if T.card = t ∧ U ⊆ T ∧ i ∉ U then h T else 0) else 0 := by
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : T.card = t ∧ U ⊆ T
  · have hcard_diff : (T \ U).card = t - U.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.2, hT.1]
    have hflt : Finset.univ.filter (fun i : Fin n => i ∈ T ∧ T.card = t ∧ U ⊆ T ∧ i ∉ U) =
        T \ U := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hT.1, hT.2]
    have hsum_i :
        (∑ i : Fin n, if i ∈ T then (if T.card = t ∧ U ⊆ T ∧ i ∉ U then h T else 0) else 0) =
        ∑ _i ∈ T \ U, h T := by
      have heq_f : ∀ i : Fin n,
          (if i ∈ T then (if T.card = t ∧ U ⊆ T ∧ i ∉ U then h T else 0) else 0) =
          (if (i ∈ T ∧ T.card = t ∧ U ⊆ T ∧ i ∉ U) then h T else 0) := by
        intro i
        by_cases hi : i ∈ T <;> by_cases hiu : i ∉ U <;>
          simp only [hi, hT.1, hT.2, hiu, ↓reduceIte, and_self, and_false, false_and, true_and]
      rw [Finset.sum_congr rfl (fun i _ => heq_f i), ← Finset.sum_filter, hflt]
    rw [hsum_i, Finset.sum_const, nsmul_eq_mul, hcard_diff]
    simp only [hT, and_self, ↓reduceIte]
  · simp only [hT, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : ¬ (T.card = t ∧ U ⊆ T ∧ i ∉ U) := fun h => hT ⟨h.1, h.2.1⟩
    simp only [hn, ↓reduceIte, ite_self]

private theorem harmonic_subset_rhs_eq {n t : Nat} (h : Finset (Fin n) → ℚ) (U : Finset (Fin n))
    (htpos : 1 ≤ t) :
    (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = t - 1 ∧ U ⊆ R),
        downOp h R) =
      ∑ i : Fin n, ∑ R : Finset (Fin n),
        if i ∉ R then (if (insert i R).card = t ∧ U ⊆ insert i R ∧ i ∉ U then h (insert i R) else 0)
        else 0 := by
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases hR : R.card = t - 1 ∧ U ⊆ R
  · simp only [hR.1, hR.2, and_self, ↓reduceIte, downOp]
    rw [← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun i : Fin n => i ∉ R) = Finset.univ \ R := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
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
      split_ifs with hc
      · rfl
      · exact absurd ⟨hcard, hsub, hnu⟩ hc
    rw [← hstep, Finset.sum_filter]
  · simp only [hR, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hni : i ∉ R
    · by_cases hcond : (insert i R).card = t ∧ U ⊆ insert i R ∧ i ∉ U
      · exfalso
        have hcard : R.card = t - 1 := by
          rw [Finset.card_insert_of_notMem hni] at hcond
          omega
        have hsub : U ⊆ R := fun u hu => by
          rcases Finset.mem_insert.mp (hcond.2.1 hu) with rfl | huR
          · exact False.elim (hcond.2.2 hu)
          · exact huR
        exact hR ⟨hcard, hsub⟩
      · simp only [hcond, ↓reduceIte, ite_self]
    · simp only [hni, ↓reduceIte]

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
        downOp h R) = 0 :=
    Finset.sum_eq_zero fun R hR => hh_down R (Finset.mem_filter.mp hR).2.1
  have hdiff_eq :
      ((t - U.card : Nat) : ℚ) *
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ U ⊆ T), h T) = 0 := by
    rw [harmonic_subset_lhs_eq h U]
    rw [Finset.sum_congr rfl fun i _ => sum_mem_eq_sum_not_mem i _,
      ← harmonic_subset_rhs_eq h U htpos]
    exact hrhs0
  have hne : ((t - U.card : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hdiff_eq).resolve_left hne

private theorem mobius_harmonic_kernel_diag {n t : Nat} (b : ℚ) (h : Finset (Fin n) → ℚ)
    (hh : IsHarmonic n t h) (R : Finset (Fin n)) (hR : R.card = t) :
    let G : Finset (Fin n) → ℚ := fun V => knapsackMoment n b (t + t - V.card)
    (∑ U ∈ R.powerset, mobiusCoeff G U *
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ U ⊆ T), h T)) =
    knapsackAltSum n b t t * h R := by
  intro G
  have hRmem : R ∈ R.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl R)
  have honly :
      (∑ U ∈ R.powerset, mobiusCoeff G U *
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ U ⊆ T), h T)) =
      mobiusCoeff G R * h R := by
    rw [← Finset.sum_erase_add _ _ hRmem]
    have hzero :
        (∑ U ∈ R.powerset.erase R, mobiusCoeff G U *
          (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ U ⊆ T), h T)) = 0 := by
      refine Finset.sum_eq_zero fun U hU => ?_
      have hne : U ≠ R := (Finset.mem_erase.mp hU).1
      have hsub : U ⊆ R := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
      have hlt : U.card < t := by
        rw [← hR]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      rw [harmonic_subset_sum_zero hh hlt, mul_zero]
    rw [hzero, zero_add]
    have hT_single : Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ R ⊆ T) = {R} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨_, hRT⟩ => (Finset.eq_of_subset_of_card_le hRT (by omega)).symm,
        fun hTR => by subst hTR; exact ⟨hR, Finset.Subset.refl _⟩⟩
    rw [hT_single, Finset.sum_singleton]
  rw [honly]
  congr 1
  dsimp only [mobiusCoeff, G]
  have hpow : R.powerset = (Finset.range (t + 1)).biUnion (fun l => R.powersetCard l) := by
    ext V
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun hVR => ⟨V.card, by have := Finset.card_le_card hVR; omega, hVR, rfl⟩,
      fun ⟨_, _, hVR, _⟩ => hVR⟩
  have hrange_split :
      (∑ V ∈ R.powerset, (-1 : ℚ) ^ (R.card - V.card) * knapsackMoment n b (t + t - V.card)) =
      ∑ l ∈ Finset.range (t + 1),
        ∑ _V ∈ R.powersetCard l, (-1 : ℚ) ^ (t - l) * knapsackMoment n b (t + t - l) := by
    rw [hpow, Finset.sum_biUnion (fun l₁ _ l₂ _ hne => Finset.disjoint_left.mpr fun V hV1 hV2 =>
      hne ((Finset.mem_powersetCard.mp hV1).2.symm.trans (Finset.mem_powersetCard.mp hV2).2))]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun V hV => ?_
    rw [(Finset.mem_powersetCard.mp hV).2, hR]
  rw [hrange_split]
  have hconst_l :
      (∑ l ∈ Finset.range (t + 1),
        ∑ _V ∈ R.powersetCard l, (-1 : ℚ) ^ (t - l) * knapsackMoment n b (t + t - l)) =
      ∑ l ∈ Finset.range (t + 1),
        (-1 : ℚ) ^ (t - l) * (Nat.choose t l : ℚ) * knapsackMoment n b (t + t - l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_const, Finset.card_powersetCard, hR, nsmul_eq_mul, mul_comm (Nat.choose t l : ℚ),
      mul_right_comm]
  rw [hconst_l]
  dsimp only [knapsackAltSum]
  refine Finset.sum_bij (fun m _ => t - m)
    (fun m hm => Finset.mem_range.mpr (by simp only [Finset.mem_range] at hm; omega))
    (fun m₁ hm₁ m₂ hm₂ heq => by simp only [Finset.mem_range] at hm₁ hm₂; omega)
    (fun l hl => ⟨t - l, Finset.mem_range.mpr (by simp only [Finset.mem_range] at hl; omega),
      by simp only [Finset.mem_range] at hl; omega⟩)
    (fun m hm => ?_)
  have hm' : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.choose_symm hm', show t + t - m = t + (t - m) by omega]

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
    have hflt :
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t ∧ U ⊆ T), h T) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t),
          if U ⊆ T then h T else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hflt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hUT : U ⊆ T
    · simp only [hUT, ↓reduceIte, mul_comm]
    · simp only [hUT, ↓reduceIte, mul_zero]
  rw [hswap]
  by_cases heq : r = t
  · subst heq
    simp only [↓reduceIte]
    exact mobius_harmonic_kernel_diag b h hh R hR
  · simp only [heq, ↓reduceIte]
    refine Finset.sum_eq_zero fun U hU => ?_
    have hlt : U.card < t := by
      have := Finset.card_le_card (Finset.mem_powerset.mp hU)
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
      · simp only [hT, ↓reduceIte, knapsackMono, monoOfFinset_deg, mul_assoc]
      · simp only [hT, ↓reduceIte, mul_zero, zero_mul]
    · simp only [polyOfHomog_coeff, hR, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [h1]
  have h2 :
      (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = r),
        f R * ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t),
          h T * knapsackMoment n b (R ∪ T).card) =
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = r),
        f R * (if r = t then knapsackAltSum n b t t * h R else 0) :=
    Finset.sum_congr rfl fun R hR =>
      congrArg (f R * ·) (mobius_harmonic_kernel b h hh R (Finset.mem_filter.mp hR).2 hrt)
  rw [h2]
  by_cases heq : r = t
  · subst heq
    simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => by rw [← mul_assoc, mul_comm (f R), mul_assoc]
  · simp only [heq, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- **Harmonic Orthogonality (`knapsackPE_harmonic_orthog`):**
for `s ≠ t` with `IsHarmonic n s h₁` and `IsHarmonic n t h₂`,
`knapsackPE n b ((polyOfHomog s h₁).mul (polyOfHomog t h₂)) = 0`. -/
theorem knapsackPE_harmonic_orthog {n s t : Nat} (b : ℚ) (h₁ h₂ : Finset (Fin n) → ℚ)
    (hh1 : IsHarmonic n s h₁) (hh2 : IsHarmonic n t h₂) (hne : s ≠ t) :
    knapsackPE n b ((polyOfHomog s h₁).mul (polyOfHomog t h₂)) = 0 := by
  rcases lt_or_gt_of_ne hne with hst | hts
  · simp only [knapsackPE_harmonic_inner b h₁ h₂ hh2 (le_of_lt hst), hne, ↓reduceIte]
  · rw [knapsackPE_eq_of_equiv (QMLPoly.mul_comm_equiv _ _)]
    simp only [knapsackPE_harmonic_inner b h₂ h₁ hh1 (le_of_lt hts), hne.symm, ↓reduceIte]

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

private theorem add_mul_add_self (x y : ℚ) :
    (x + y) * (x + y) = x * x + (2 * (x * y) + y * y) := by ring

private theorem knapsackPE_sumHomog_cross_zero {n d t : Nat} (b : ℚ)
    (H : Nat → Finset (Fin n) → ℚ) (hH_harm : ∀ u ≤ d, IsHarmonic n u (H u)) (ht_le : t ≤ d) :
    ∀ (ys : List Nat), t ∉ ys → ys.Nodup → (∀ y ∈ ys, y ≤ d) →
      knapsackPE n b ((polyOfHomog t (H t)).mul (sumHomog H ys)) = 0 := by
  intro ys hty hndy hys
  induction ys with
  | nil =>
      rw [sumHomog, List.foldr_nil, knapsackPE_eq_of_equiv (qmlPoly_mul_zero_equiv _), knapsackPE_zero]
  | cons u urest ihu =>
      rw [sumHomog, List.foldr_cons]
      change knapsackPE n b
        ((polyOfHomog t (H t)).mul ((polyOfHomog u (H u)).add (sumHomog H urest))) = 0
      rw [knapsackPE_eq_of_equiv (QMLPoly.mul_add_equiv _ _ _), knapsackPE_add]
      have hne_tu : t ≠ u := fun h => hty (h ▸ List.mem_cons_self)
      have h0 := knapsackPE_harmonic_orthog b (H t) (H u)
        (hH_harm t ht_le) (hH_harm u (hys u List.mem_cons_self)) hne_tu
      have htail := ihu (fun h => hty (List.mem_cons_of_mem _ h))
        (List.nodup_cons.mp hndy).2 (fun y hy => hys y (List.mem_cons_of_mem _ hy))
      rw [h0, htail, zero_add]

private theorem knapsackPE_sumHomog_diag {n d : Nat} (b : ℚ) (H : Nat → Finset (Fin n) → ℚ)
    (hH_harm : ∀ u ≤ d, IsHarmonic n u (H u)) :
    ∀ (xs : List Nat), xs.Nodup → (∀ t ∈ xs, t ≤ d) →
      knapsackPE n b ((sumHomog H xs).mul (sumHomog H xs)) =
        ∑ t ∈ xs.toFinset, knapsackPE n b ((polyOfHomog t (H t)).mul (polyOfHomog t (H t))) := by
  intro xs hnd hxs
  induction xs with
  | nil =>
      simp only [List.toFinset_nil, Finset.sum_empty]
      rw [sumHomog, List.foldr_nil, knapsackPE_eq_of_equiv (qmlPoly_zero_mul_equiv _), knapsackPE_zero]
  | cons t rest ih =>
      obtain ⟨ht_nin, hnd'⟩ := List.nodup_cons.mp hnd
      have ht_le : t ≤ d := hxs t List.mem_cons_self
      have hrest_le : ∀ y ∈ rest, y ≤ d := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hcross := knapsackPE_sumHomog_cross_zero b H hH_harm ht_le rest ht_nin hnd' hrest_le
      have hexp_mul :
          (((polyOfHomog t (H t)).add (sumHomog H rest)).mul
            ((polyOfHomog t (H t)).add (sumHomog H rest))).Equiv
          (((polyOfHomog t (H t)).mul (polyOfHomog t (H t))).add
            ((((polyOfHomog t (H t)).mul (sumHomog H rest)).scale 2).add
              ((sumHomog H rest).mul (sumHomog H rest)))) := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        simp only [QMLPoly.evalQ_add, QMLPoly.evalQ_mul, QMLPoly.evalQ_scale]
        exact add_mul_add_self _ _
      rw [sumHomog, List.foldr_cons]
      change knapsackPE n b
        (((polyOfHomog t (H t)).add (sumHomog H rest)).mul
          ((polyOfHomog t (H t)).add (sumHomog H rest))) = _
      rw [knapsackPE_eq_of_equiv hexp_mul, knapsackPE_add, knapsackPE_add, knapsackPE_scale,
        hcross, mul_zero, zero_add, List.toFinset_cons,
        Finset.sum_insert (fun h => ht_nin (List.mem_toFinset.mp h)), ih hnd' hrest_le]

private theorem sq_add_mul_diff (x e k : ℚ) :
    (x + e * k) * (x + e * k) = x * x + (x + e * k + x) * e * k := by ring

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
  let Q : QMLPoly n := sumHomog H (List.range (d + 1))
  have hQ_deg : Q.maxDeg ≤ d :=
    sumHomog_maxDeg_le H (List.range (d + 1)) fun t ht => Nat.lt_succ_iff.mp (List.mem_range.mp ht)
  have hsq_eq : knapsackPE n (knapsackHalfInt k) (q.mul q) =
      knapsackPE n (knapsackHalfInt k) (Q.mul Q) := by
    by_cases hd0 : d = 0
    · have herr_z : err = QMLPoly.zero n := herr0 hd0
      have hqQ : q.Equiv Q := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        have h1 := QMLPoly.evalQ_eq_of_equiv heq a
        change q.evalQ a = (Q.add (err.mul (knapsackPoly n (knapsackHalfInt k)))).evalQ a at h1
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_mul, herr_z, QMLPoly.evalQ_zero, zero_mul, add_zero] at h1
        exact h1
      exact knapsackPE_eq_of_equiv (QMLPoly.equiv_mul hqQ hqQ)
    · have hid_diff : (q.mul q).Equiv
          ((Q.mul Q).add (((q.add Q).mul err).mul (knapsackPoly n (knapsackHalfInt k)))) := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        have h1 := QMLPoly.evalQ_eq_of_equiv heq a
        change q.evalQ a = (Q.add (err.mul (knapsackPoly n (knapsackHalfInt k)))).evalQ a at h1
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_mul] at h1
        rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_mul, QMLPoly.evalQ_mul,
          QMLPoly.evalQ_mul, QMLPoly.evalQ_add, h1]
        exact sq_add_mul_diff _ _ _
      have herr_lt : ((q.add Q).mul err).maxDeg < n := by
        have h1 := QMLPoly.maxDeg_mul_le (q.add Q) err
        have h2 := QMLPoly.maxDeg_add_le q Q
        omega
      rw [knapsackPE_eq_of_equiv hid_diff, knapsackPE_add,
        knapsackPE_annihilates_knapsack_eq _ _ herr_lt, add_zero]
  rw [hsq_eq, knapsackPE_sumHomog_diag (knapsackHalfInt k) H hH_harm (List.range (d + 1))
    List.nodup_range (fun t ht => Nat.lt_succ_iff.mp (List.mem_range.mp ht))]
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

private theorem knapsackPE_sqTerms_nonneg {n k : Nat} (hk : k < n)
    (ts : List (SoSSquareTerm n))
    (hts : ∀ t ∈ ts, 2 * t.poly.maxDeg ≤ 2 * min (k + 1) (min (n - k) (n / 2))) :
    0 ≤ knapsackPE n (knapsackHalfInt k) (sqTermsPoly ts) := by
  dsimp only [sqTermsPoly]
  induction ts with
  | nil => simp only [List.foldr_nil, knapsackPE_zero, le_refl]
  | cons t rest ih =>
      simp only [List.foldr_cons, knapsackPE_add, knapsackPE_scale]
      refine add_nonneg (mul_nonneg t.coeff_nonneg ?_)
        (ih fun y hy => hts y (List.mem_cons_of_mem _ hy))
      exact knapsackPE_psd_up_to_degree hk t.poly (by have := hts t List.mem_cons_self; omega)

private theorem polySoSAxTerms_knapsackPE_zero {n k D : Nat}
    (ts : List (PolySoSAxiomTerm n))
    (hmem : ∀ t ∈ ts, t.ineq ∈ knapsackPolySystem n k)
    (hts : ∀ t ∈ ts, 2 * t.mult.maxDeg + 1 ≤ D)
    (hD : D < 2 * min (k + 1) (n - k)) :
    knapsackPE n (knapsackHalfInt k)
      (ts.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
        (QMLPoly.zero n)) = 0 := by
  induction ts with
  | nil => simp only [List.foldr_nil, knapsackPE_zero]
  | cons t rest ih =>
      simp only [List.foldr_cons, knapsackPE_add, knapsackPE_scale]
      rw [ih (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
        (fun y hy => hts y (List.mem_cons_of_mem _ hy)), add_zero]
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
            (cpLineqToQMLPoly_knapsackLower_equiv n k)).trans (QMLPoly.mul_scale_equiv 2 _ _)
        rw [knapsackPE_eq_of_equiv hev, knapsackPE_scale,
          knapsackPE_annihilates_knapsack_eq _ _ hdeg_lt_n, mul_zero, mul_zero]
      · rw [heq]
        have hev : ((t.mult.mul t.mult).mul (cpLineqToQMLPoly (knapsackUpperIneq n k))).Equiv
            (((t.mult.mul t.mult).mul (knapsackPoly n (knapsackHalfInt k))).scale (-2)) :=
          (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _)
            (cpLineqToQMLPoly_knapsackUpper_equiv n k)).trans (QMLPoly.mul_scale_equiv (-2) _ _)
        rw [knapsackPE_eq_of_equiv hev, knapsackPE_scale,
          knapsackPE_annihilates_knapsack_eq _ _ hdeg_lt_n, mul_zero, mul_zero]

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
    omega
  have hid : π.idealMult.terms ≠ [] → π.idealMult.maxDeg < n := by
    intro hne
    have h1 : π.idealMult.maxDeg + 1 ≤ π.degree := by
      have h2 : (if π.idealMult.terms = [] then 0 else π.idealMult.maxDeg + 1) ≤ π.degree :=
        le_max_right _ _
      simpa only [hne, ↓reduceIte] using h2
    omega
  have hval : knapsackPE n (knapsackHalfInt k)
      ((sqTermsPoly π.sqTerms).add (π.idealMult.mul (knapsackPoly n (knapsackHalfInt k)))) = -1 := by
    rw [knapsackPE_eq_of_equiv π.refutes, knapsackPE_const]
  have hsq_nn := knapsackPE_sqTerms_nonneg hk π.sqTerms hsq
  have hid_0 : knapsackPE n (knapsackHalfInt k)
      (π.idealMult.mul (knapsackPoly n (knapsackHalfInt k))) = 0 := by
    by_cases hnil : π.idealMult.terms = []
    · have hz : (π.idealMult.mul (knapsackPoly n (knapsackHalfInt k))).Equiv (QMLPoly.zero n) :=
        qmlPoly_equiv_of_forall_eval fun a => by
          rw [QMLPoly.evalQ_mul, show π.idealMult.evalQ a = 0 by simp [QMLPoly.evalQ, hnil],
            zero_mul, QMLPoly.evalQ_zero]
      rw [knapsackPE_eq_of_equiv hz, knapsackPE_zero]
    · exact knapsackPE_annihilates_knapsack_eq (knapsackHalfInt k) π.idealMult (hid hnil)
  rw [knapsackPE_add, hid_0, add_zero] at hval
  exact absurd (hval ▸ hsq_nn) (by decide)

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
    rw [knapsackPE_eq_of_equiv π.refutes, knapsackPE_const]
  have hsq_nn := knapsackPE_sqTerms_nonneg hk π.sqTerms hsq
  have hax_0 := polySoSAxTerms_knapsackPE_zero π.axTerms π.ineqs_valid haxDeg hdeg_lt
  rw [polySoSCombPoly, knapsackPE_add, hax_0, add_zero] at hval
  exact absurd (hval ▸ hsq_nn) (by decide)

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
  | zero => simp only [fallingPoly, QMLPoly.maxDeg_one, le_refl]
  | succ m' ih =>
      dsimp only [fallingPoly]
      refine le_trans (QMLPoly.maxDeg_mul_le _ _) ?_
      have hsub : (P.sub (QMLPoly.const n (m' : ℚ))).maxDeg ≤ 1 := by
        dsimp only [QMLPoly.sub, QMLPoly.neg]
        exact le_trans (QMLPoly.maxDeg_add_le _ _)
          (max_le hP (le_trans (QMLPoly.maxDeg_scale_le _ _) (by simp only [QMLPoly.maxDeg_const,
            Nat.zero_le])))
      omega

private theorem fallingPoly_step_arith (f f0 p b m r : ℚ) (h : f - f0 = r * (p - b)) :
    f * (p - m) - f0 * (b - m) = (f + (b - m) * r) * (p - b) := by
  have hf : f = r * (p - b) + f0 := eq_add_of_sub_eq h
  rw [hf]
  ring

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
      refine ⟨QMLPoly.zero n, by simp only [qmlPoly_maxDeg_zero, Nat.zero_le], ?_⟩
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      rw [qmlPoly_evalQ_sub, QMLPoly.evalQ_mul, fallingPoly, fallingFact_zero,
        QMLPoly.evalQ_one, QMLPoly.evalQ_const, QMLPoly.evalQ_zero, zero_mul, sub_self]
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
        exact fallingPoly_step_arith _ _ _ _ _ _ h1

/-- Evaluation of `fallingPoly (sumVarsPoly n) m` on `a : Assignment n` equals
`fallingFact (assignWeight a) m`. -/
theorem fallingPoly_sumVars_evalQ {n m : Nat} (a : Assignment n) :
    (fallingPoly (sumVarsPoly n) m).evalQ a = fallingFact (assignWeight a : ℚ) m := by
  induction m with
  | zero => simp only [fallingPoly, QMLPoly.evalQ_one, fallingFact_zero]
  | succ m' ih =>
      dsimp only [fallingPoly]
      rw [QMLPoly.evalQ_mul, qmlPoly_evalQ_sub, sumVarsPoly_evalQ, QMLPoly.evalQ_const, ih,
        fallingFact_succ]

/-- Sum of complementary Boolean variables `∑_{i < n} (1 - x_i)`. -/
def sumCompVarsPoly (n : Nat) : QMLPoly n :=
  (List.finRange n).foldr (fun i acc => ((QMLPoly.one n).sub (QMLPoly.var i)).add acc)
    (QMLPoly.zero n)

private theorem qmlPoly_one_sub_var_maxDeg_le {n : Nat} (i : Fin n) :
    ((QMLPoly.one n).sub (QMLPoly.var i)).maxDeg ≤ 1 := by
  dsimp only [QMLPoly.sub, QMLPoly.neg]
  exact le_trans (QMLPoly.maxDeg_add_le _ _)
    (max_le (by simp only [QMLPoly.maxDeg_one, Nat.zero_le])
      (le_trans (QMLPoly.maxDeg_scale_le _ _) (qmlPoly_maxDeg_var_le i)))

/-- `sumCompVarsPoly n` has syntactic degree at most `1`. -/
theorem sumCompVarsPoly_maxDeg_le (n : Nat) : (sumCompVarsPoly n).maxDeg ≤ 1 := by
  dsimp only [sumCompVarsPoly]
  induction (List.finRange n) with
  | nil => simp only [List.foldr_nil, qmlPoly_maxDeg_zero, Nat.zero_le]
  | cons i rest ih =>
      simp only [List.foldr_cons]
      exact le_trans (QMLPoly.maxDeg_add_le _ _) (max_le (qmlPoly_one_sub_var_maxDeg_le i) ih)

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
    | nil => simp only [List.foldr_nil, QMLPoly.evalQ_zero, List.length_nil, Nat.cast_zero,
        List.filter_nil, sub_self]
    | cons i rest ih =>
        simp only [List.foldr_cons, QMLPoly.evalQ_add, qmlPoly_evalQ_sub, QMLPoly.evalQ_one,
          qmlPoly_evalQ_var_eq, ih, List.length_cons, List.filter_cons]
        cases a i
        · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Nat.cast_add, Nat.cast_one]
          rw [add_comm (1 : ℚ), sub_add_eq_add_sub]
        · simp only [↓reduceIte, sub_self, zero_add, List.length_cons, Nat.cast_add, Nat.cast_one,
            add_sub_add_right_eq_sub]
  rw [hgen (List.finRange n), List.length_finRange]
  rfl

/-- Complementary monomial `∏_{i ∈ T} (1 - x_i)` as a `QMLPoly n`. -/
noncomputable def compMonoQMLPoly {n : Nat} (T : Finset (Fin n)) : QMLPoly n :=
  T.toList.foldr (fun i acc => ((QMLPoly.one n).sub (QMLPoly.var i)).mul acc) (QMLPoly.one n)

/-- `compMonoQMLPoly T` has syntactic degree at most `T.card`. -/
theorem compMonoQMLPoly_maxDeg_le {n : Nat} (T : Finset (Fin n)) :
    (compMonoQMLPoly T).maxDeg ≤ T.card := by
  dsimp only [compMonoQMLPoly]
  rw [← Finset.length_toList T]
  induction T.toList with
  | nil => simp only [List.foldr_nil, QMLPoly.maxDeg_one, List.length_nil, le_refl]
  | cons i rest ih =>
      simp only [List.foldr_cons, List.length_cons]
      have hmul := QMLPoly.maxDeg_mul_le ((QMLPoly.one n).sub (QMLPoly.var i))
        (rest.foldr (fun i acc => ((QMLPoly.one n).sub (QMLPoly.var i)).mul acc) (QMLPoly.one n))
      have h1 := qmlPoly_one_sub_var_maxDeg_le i
      omega

private theorem fallingPoly_sumCompVars_evalQ {n m : Nat} (a : Assignment n) :
    (fallingPoly (sumCompVarsPoly n) m).evalQ a =
      fallingFact ((n - assignWeight a : Nat) : ℚ) m := by
  have hle : assignWeight a ≤ n := by
    dsimp only [assignWeight]
    have h1 := List.length_filter_le (fun i => a i) (List.finRange n)
    rwa [List.length_finRange] at h1
  induction m with
  | zero => simp only [fallingPoly, QMLPoly.evalQ_one, fallingFact_zero]
  | succ m' ih =>
      dsimp only [fallingPoly]
      rw [QMLPoly.evalQ_mul, qmlPoly_evalQ_sub, sumCompVarsPoly_evalQ, QMLPoly.evalQ_const, ih,
        fallingFact_succ, Nat.cast_sub hle]

private theorem prod_sub_nat_eq_choose_mul_fact (w m : Nat) :
    fallingFact (w : ℚ) m = ((Nat.choose w m * Nat.factorial m : Nat) : ℚ) := by
  induction m with
  | zero => simp only [fallingFact_zero, Nat.choose_zero_right, Nat.factorial_zero, mul_one,
      Nat.cast_one]
  | succ m' ih =>
      rw [fallingFact_succ, ih]
      by_cases hm : m' < w
      · have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m' ≤ w)
        have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m' + 1 ≤ w)
        have hfac : Nat.factorial (w - m') = (w - m') * Nat.factorial (w - (m' + 1)) := by
          rw [show w - m' = (w - (m' + 1)) + 1 by omega, Nat.factorial_succ]
        rw [hfac, ← mul_assoc] at h1
        have hpos : 0 < Nat.factorial (w - (m' + 1)) := Nat.factorial_pos _
        have hnat : Nat.choose w (m' + 1) * Nat.factorial (m' + 1) =
            Nat.choose w m' * Nat.factorial m' * (w - m') :=
          Nat.eq_of_mul_eq_mul_right hpos (h2.trans h1.symm)
        have hcast : ((Nat.choose w (m' + 1) * Nat.factorial (m' + 1) : Nat) : ℚ) =
            ((Nat.choose w m' * Nat.factorial m' : Nat) : ℚ) * ((w - m' : Nat) : ℚ) := by
          exact_mod_cast hnat
        rw [← Nat.cast_sub (by omega : m' ≤ w)]
        exact hcast.symm
      · have hc1 : Nat.choose w (m' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hc1, Nat.zero_mul, Nat.cast_zero]
        by_cases heq : w = m'
        · subst heq; simp only [sub_self, mul_zero]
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
      exact (Finset.mem_filter.mp (hsub ((mem_monoOfFinset_vars T v).mp hv))).2
    simp only [hall, ↓reduceIte]
  · simp only [hsub, ↓reduceIte]
    obtain ⟨i, hiT, hni⟩ := Finset.not_subset.mp hsub
    have ha : a i = false := by
      cases hai : a i
      · rfl
      · exfalso; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩)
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
    | nil => simp only [List.foldr_nil, QMLPoly.evalQ_one, List.not_mem_nil, false_implies,
        implies_true, ↓reduceIte]
    | cons i rest ih =>
        simp only [List.foldr_cons, QMLPoly.evalQ_mul, qmlPoly_evalQ_sub, QMLPoly.evalQ_one,
          qmlPoly_evalQ_var_eq, ih, List.mem_cons]
        cases hai : a i <;> simp [hai]
  rw [hgen T.toList]
  have hiff : (∀ i ∈ T.toList, a i = false) ↔
      T ⊆ Finset.univ.filter (fun i : Fin n => a i = false) :=
    ⟨fun h x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_toList.mpr hx)⟩,
      fun h x hx => (Finset.mem_filter.mp (h (Finset.mem_toList.mp hx))).2⟩
  split_ifs with h1 h2 h2'
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2') h1
  · rfl

private theorem assignWeight_eq_filter_card {n : Nat} (a : Assignment n) :
    assignWeight a = (Finset.univ.filter (fun i : Fin n => a i = true)).card := by
  dsimp only [assignWeight]
  have hnd : ((List.finRange n).filter (fun i => a i)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Finset.mem_filter,
    Finset.mem_univ]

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
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases a i <;> simp only [Bool.false_eq_true, or_true, true_or]
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
  omega

private theorem knapsack_sos_ub_sq_eval {n : Nat} (m : Nat) (scalePos : ℚ)
    (hscale_nn : 0 ≤ scalePos) (P : Finset (Fin n) → QMLPoly n) (bitVal : Bool)
    (hP : ∀ T (a : Assignment n), (P T).evalQ a =
      if T ⊆ Finset.univ.filter (fun i : Fin n => a i = bitVal) then 1 else 0)
    (a : Assignment n) :
    let Ts := (Finset.univ.filter (fun T : Finset (Fin n) => T.card = m)).toList
    (sqTermsPoly (Ts.map (fun T => ⟨scalePos, hscale_nn, P T⟩))).evalQ a =
      scalePos * (Nat.choose (Finset.univ.filter (fun i : Fin n => a i = bitVal)).card m : ℚ) := by
  intro Ts
  dsimp only [sqTermsPoly]
  have hfold : ∀ ts : List (Finset (Fin n)), ts.Nodup →
      ((ts.map (fun T => (⟨scalePos, hscale_nn, P T⟩ : SoSSquareTerm n))).foldr
        (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)).evalQ a =
      scalePos *
        ((ts.filter (fun T => decide (T ⊆ Finset.univ.filter (fun i : Fin n => a i = bitVal)))).length : ℚ) := by
    intro ts hnd
    induction ts with
    | nil => simp only [List.map_nil, List.foldr_nil, QMLPoly.evalQ_zero, List.filter_nil,
        List.length_nil, Nat.cast_zero, mul_zero]
    | cons T rest ih =>
        obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_mul, hP T a, ih hnd', List.filter_cons]
        by_cases hsub : T ⊆ Finset.univ.filter (fun i : Fin n => a i = bitVal)
        · simp only [hsub, ↓reduceIte, mul_one, decide_true, List.length_cons, Nat.cast_add,
            Nat.cast_one, mul_add, add_comm]
        · simp only [hsub, ↓reduceIte, mul_zero, zero_add, decide_false, Bool.false_eq_true]
  rw [hfold Ts (Finset.nodup_toList _)]
  congr 1
  have hflt_card :
      (Ts.filter (fun T => decide (T ⊆ Finset.univ.filter (fun i : Fin n => a i = bitVal)))).length =
      ((Finset.univ.filter (fun i : Fin n => a i = bitVal)).powersetCard m).card := by
    have hnd2 :
        (Ts.filter (fun T => decide (T ⊆ Finset.univ.filter (fun i : Fin n => a i = bitVal)))).Nodup :=
      (Finset.nodup_toList _).filter _
    rw [← List.toFinset_card_of_nodup hnd2]
    congr 1
    ext T
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Ts]
    exact ⟨fun ⟨hc, hs⟩ => ⟨hs, hc⟩, fun ⟨hs, hc⟩ => ⟨hc, hs⟩⟩
  rw [hflt_card, Finset.card_powersetCard]

private theorem knapsack_sos_ub_hcpos (k : Nat) :
    0 < -fallingFact (knapsackHalfInt k) (k + 2) := by
  rw [fallingFact_succ]
  have h1 : 0 < fallingFact (knapsackHalfInt k) (k + 1) :=
    fallingFact_halfInt_pos (le_refl _)
  have h2 : knapsackHalfInt k - ((k + 1 : Nat) : ℚ) = -(1 / 2 : ℚ) := by
    dsimp only [knapsackHalfInt]
    push_cast
    ring
  rw [h2, mul_neg, neg_neg]
  exact mul_pos h1 (by norm_num)

private theorem knapsack_sos_ub_arith_lo (w f c : ℚ) (hc : c ≠ 0) :
    (f / (-c)) * w + -(1 / (-c)) * (w * f - c) = -1 := by
  field_simp [hc]
  ring

private theorem knapsack_sos_ub_arith_hi (w f c : ℚ) (hc : c ≠ 0) :
    (f / (-c)) * w + (1 / (-c)) * (c - w * f) = -1 := by
  field_simp [hc]
  ring

private theorem knapsack_ub_kn_rel (n k w : Nat) (hk : k < n) :
    ((n : ℚ) - (w : ℚ)) - knapsackHalfInt (n - k - 1) = -((w : ℚ) - knapsackHalfInt k) := by
  dsimp only [knapsackHalfInt]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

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
    have hcpos : 0 < cneg := knapsack_sos_ub_hcpos k
    let scalePos : ℚ := (Nat.factorial m : ℚ) / cneg
    have hscale_nn : 0 ≤ scalePos := div_nonneg (Nat.cast_nonneg _) (le_of_lt hcpos)
    let Ts := (Finset.univ.filter (fun T : Finset (Fin n) => T.card = m)).toList
    let sqTerms : List (SoSSquareTerm n) :=
      Ts.map (fun T => ⟨scalePos, hscale_nn, QMLPoly.ofMono (monoOfFinset T) 1⟩)
    obtain ⟨R, hR_deg, hR_eq⟩ :=
      fallingPoly_sub_const_factor (sumVarsPoly n) (sumVarsPoly_maxDeg_le n) b m
    let idealMult := R.scale (-(1 / cneg))
    have href : ((sqTermsPoly sqTerms).add (idealMult.mul (knapsackPoly n b))).Equiv
        (QMLPoly.const n (-1)) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      have hsq_eval := knapsack_sos_ub_sq_eval m scalePos hscale_nn
        (fun T => QMLPoly.ofMono (monoOfFinset T) 1) true mono_evalQ_indicator a
      rw [← assignWeight_eq_filter_card] at hsq_eval
      have hid_eval := QMLPoly.evalQ_eq_of_equiv hR_eq a
      rw [qmlPoly_evalQ_sub, fallingPoly_sumVars_evalQ, QMLPoly.evalQ_const, QMLPoly.evalQ_mul,
        prod_sub_nat_eq_choose_mul_fact] at hid_eval
      change _ = R.evalQ a * (knapsackPoly n b).evalQ a at hid_eval
      rw [QMLPoly.evalQ_add, hsq_eval, QMLPoly.evalQ_mul, QMLPoly.evalQ_scale, QMLPoly.evalQ_const]
      have hne : fallingFact b m ≠ 0 := neg_ne_zero.mp (ne_of_gt hcpos)
      have hid_mul : R.evalQ a * (knapsackPoly n b).evalQ a =
          (Nat.choose (assignWeight a) m : ℚ) * (Nat.factorial m : ℚ) - fallingFact b m := by
        push_cast at hid_eval
        exact hid_eval.symm
      rw [mul_assoc (-(1 / cneg)), hid_mul]
      exact knapsack_sos_ub_arith_lo _ _ _ hne
    refine ⟨⟨sqTerms, idealMult, href⟩, ?_⟩
    dsimp only [KnapsackSoSRefutation.degree]
    have hmin : min (k + 1) (n - k) = k + 1 := min_eq_left hside
    have hsq_deg : sqTermsDegree sqTerms ≤ 2 * min (k + 1) (n - k) + 2 := by
      rw [sqTermsDegree_le_iff]
      intro t ht
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp ht
      have hTcard : T.card = m := (Finset.mem_filter.mp (Finset.mem_toList.mp hT)).2
      have hmd : (QMLPoly.ofMono (monoOfFinset T) 1).maxDeg ≤ m :=
        le_trans (QMLPoly.maxDeg_ofMono_le _ _) (by rw [monoOfFinset_deg, hTcard])
      dsimp only
      omega
    have hid_deg : (if idealMult.terms = [] then 0 else idealMult.maxDeg + 1) ≤
        2 * min (k + 1) (n - k) + 2 := by
      split_ifs
      · omega
      · have h1 := QMLPoly.maxDeg_scale_le (-(1 / cneg)) R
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
      rw [show n - k + 1 = (n - k - 1) + 2 by omega]
      exact knapsack_sos_ub_hcpos (n - k - 1)
    let scalePos : ℚ := (Nat.factorial m : ℚ) / cneg
    have hscale_nn : 0 ≤ scalePos := div_nonneg (Nat.cast_nonneg _) (le_of_lt hcpos)
    let Ts := (Finset.univ.filter (fun T : Finset (Fin n) => T.card = m)).toList
    let sqTerms : List (SoSSquareTerm n) :=
      Ts.map (fun T => ⟨scalePos, hscale_nn, compMonoQMLPoly T⟩)
    obtain ⟨R, hR_deg, hR_eq⟩ :=
      fallingPoly_sub_const_factor (sumCompVarsPoly n) (sumCompVarsPoly_maxDeg_le n) b' m
    let idealMult := R.scale (1 / cneg)
    have href : ((sqTermsPoly sqTerms).add (idealMult.mul (knapsackPoly n b))).Equiv
        (QMLPoly.const n (-1)) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      have hsq_eval := knapsack_sos_ub_sq_eval m scalePos hscale_nn
        compMonoQMLPoly false compMono_evalQ_indicator a
      rw [← compWeight_eq_filter_card] at hsq_eval
      have hid_eval := QMLPoly.evalQ_eq_of_equiv hR_eq a
      rw [qmlPoly_evalQ_sub, fallingPoly_sumCompVars_evalQ, QMLPoly.evalQ_const, QMLPoly.evalQ_mul,
        qmlPoly_evalQ_sub, sumCompVarsPoly_evalQ, QMLPoly.evalQ_const,
        prod_sub_nat_eq_choose_mul_fact] at hid_eval
      have hkn_rel : ((n : ℚ) - (assignWeight a : ℚ)) - b' = -(knapsackPoly n b).evalQ a := by
        rw [knapsackPoly_evalQ]
        exact knapsack_ub_kn_rel n k (assignWeight a) hk
      rw [hkn_rel, mul_neg] at hid_eval
      rw [QMLPoly.evalQ_add, hsq_eval, QMLPoly.evalQ_mul, QMLPoly.evalQ_scale, QMLPoly.evalQ_const]
      have hne : fallingFact b' m ≠ 0 := neg_ne_zero.mp (ne_of_gt hcpos)
      have hid_mul : R.evalQ a * (knapsackPoly n b).evalQ a =
          fallingFact b' m - (Nat.choose (n - assignWeight a) m : ℚ) * (Nat.factorial m : ℚ) := by
        push_cast at hid_eval
        rw [← neg_neg (R.evalQ a * _), ← hid_eval, neg_sub]
      rw [mul_assoc (1 / cneg), hid_mul]
      exact knapsack_sos_ub_arith_hi _ _ _ hne
    refine ⟨⟨sqTerms, idealMult, href⟩, ?_⟩
    dsimp only [KnapsackSoSRefutation.degree]
    have hmin : min (k + 1) (n - k) = n - k := min_eq_right (le_of_lt hside')
    have hsq_deg : sqTermsDegree sqTerms ≤ 2 * min (k + 1) (n - k) + 2 := by
      rw [sqTermsDegree_le_iff]
      intro t ht
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp ht
      have hTcard : T.card = m := (Finset.mem_filter.mp (Finset.mem_toList.mp hT)).2
      have hmd : (compMonoQMLPoly T).maxDeg ≤ m :=
        le_trans (compMonoQMLPoly_maxDeg_le T) (le_of_eq hTcard)
      dsimp only
      omega
    have hid_deg : (if idealMult.terms = [] then 0 else idealMult.maxDeg + 1) ≤
        2 * min (k + 1) (n - k) + 2 := by
      split_ifs
      · omega
      · have h1 := QMLPoly.maxDeg_scale_le (1 / cneg) R
        dsimp only [idealMult]
        omega
    exact max_le hsq_deg hid_deg

end PNP.GrigorievKnapsackSoSLowerBound
