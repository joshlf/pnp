/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SumOfSquaresCoreAndDuality
import PNP.SoSAndSheraliAdamsAtlas
import PNP.LovaszSchrijverPSDCore
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Grigoriev's Symmetric Rational Pseudo-Expectation for the Knapsack Polynomial System

This module establishes the foundational algebraic objects and exact rational identities for
Grigoriev's (*Comput. Complex.* 10(2):139–154, 2001) and Laurent's
(*Math. Oper. Res.* 28(4):871–883, 2003) Sum-of-Squares (`SoS`) / Positivstellensatz analysis of
the Boolean Knapsack equation `∑_{i < n} x_i = b` (specifically half-integer `b = k + 1 / 2`):

1. **Canonical Bijection `Monomial n ≃ Finset (Fin n)` (`monoOfFinset`, `monoToFinset`):**
   - Connects the strictly-sorted variable-list multilinear monomials `Monomial n` of
     `PNP.SheraliAdamsCore` and `PNP.SumOfSquaresCoreAndDuality` bijectively to `Finset (Fin n)`,
     translating idempotent multiplication `Monomial.mul` to set union `S ∪ T` and degree to
     cardinality `S.card`.
   - Expresses `evalLinearQ μ p` and bilinear products `evalLinearQ μ (p.mul q)` directly as
     `Finset` sums over `Finset (Fin n)`.

2. **Knapsack Polynomial & Linear-Inequality Systems (`knapsackPoly`, `knapsackPolySystem`):**
   - Formalizes both the multilinear polynomial equation `∑_{i < n} x_i - b = 0` (`knapsackPoly`)
     and the equivalent `0/1` integer linear inequality pair `2 ∑ x_i ≥ 2k + 1`,
     `-2 ∑ x_i ≥ -(2k + 1)` (`knapsackPolySystem n k : PolySystem n`), proving unsatisfiability
     over `{0, 1}^n` for every half-integer `b = k + 1 / 2`.

3. **Falling Factorials & Grigoriev's Symmetric Linear Functional (`knapsackPE`):**
   - Defines `fallingFact x s = ∏_{j = 0}^{s - 1} (x - j)` and Grigoriev's exact symmetric
     functional `knapsackPE n b` mapping every multilinear monomial `x_S` (`|S| = s`) to
     `fallingFact b s / fallingFact n s`.
   - Proves `knapsackPE n b 1 = 1`, exact Knapsack ideal annihilation
     `knapsackPE n b (r · (∑ x_i - b)) = 0` for all `r` with `r.maxDeg < n`, and Booleanity
     annihilation `x_i² - x_i = 0`.
   - Proves the exact closed-form alternating junta evaluation
     `knapsackPE n b (∏_{i ∈ A} x_i · ∏_{j ∈ B} (1 - x_j)) = (b)_|A| (n - b)_|B| / (n)_{|A|+|B|}`
     and its strict positivity for `b = k + 1 / 2`, `|A| ≤ k + 1`, `|B| ≤ n - k`.

4. **Knapsack & PolySystem `SoS` Refutations and Pseudo-Expectation Duality:**
   - Defines `KnapsackSoSRefutation`, general `PolySoSRefutation`, and degree-`D`
     `KnapsackSoSPseudoExp`, proving soundness, weak semidefinite duality, rational
     Cauchy–Schwarz, and exact degree/size-preserving embedding of
     `PolySoSRefutation (knapsackPolySystem n k)` into `KnapsackSoSRefutation n (k + 1 / 2)`.

## Relation to Prior Lean 4 Mechanizations

This development builds directly on our published semi-algebraic proof-complexity modules
(`PNP.SumOfSquaresCoreAndDuality`, `PNP.AtseriasHakoniemiSizeDegree`,
`PNP.SoSAndSheraliAdamsAtlas`, `PNP.LovaszSchrijverPSDCore`, `PNP.ChvatalGomoryRankCore`) and
constructively complements external Lean 4 algebraic proof-complexity formalizations including
`cslib-community/cslib-frontier` (`Logics/Propositional/Algebraic/SumOfSquares/*` and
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

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KnapsackSymmetricPseudoExpCore

open Classical
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval)
open PNP.LovaszSchrijverPSDCore (cpLineqToQMLPoly cpLineqToQMLPoly_maxDeg_le
  cpLineqToQMLPoly_evalQ_nonneg_iff qmlPoly_evalQ_var_eq qmlPoly_maxDeg_var_le)
open PNP.ChvatalGomoryRankCore (PolySystem IntSol cpHoldsQ_assignToRat_iff)

/-! ## Section 1: Canonical Bijection `Monomial n ≃ Finset (Fin n)` & `Finset` Linear Evaluation -/

private theorem isMonoSorted_cons_iff_local {n : Nat} {u : Fin n} {vs : List (Fin n)} :
    IsMonoSorted (u :: vs) = true ↔ IsMonoSorted vs = true ∧ (∀ v ∈ vs, u.val < v.val) := by
  induction vs generalizing u with
  | nil => exact ⟨fun _ => ⟨rfl, fun _ h => nomatch h⟩, fun _ => rfl⟩
  | cons v rest ih =>
      dsimp only [IsMonoSorted]
      rw [Bool.and_eq_true, decide_eq_true_eq, ih (u := v)]
      constructor
      · rintro ⟨huv, hrest, hall⟩
        refine ⟨⟨hrest, hall⟩, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact huv
        · exact Nat.lt_trans huv (hall w hmem)
      · rintro ⟨⟨hrest, hall'⟩, hall⟩
        exact ⟨hall v List.mem_cons_self, hrest, hall'⟩

private theorem isMonoSorted_filter {n : Nat} (p : Fin n → Bool) {xs : List (Fin n)}
    (hs : IsMonoSorted xs = true) : IsMonoSorted (xs.filter p) = true := by
  induction xs with
  | nil => rfl
  | cons u rest ih =>
      obtain ⟨hrest, hall⟩ := isMonoSorted_cons_iff_local.mp hs
      dsimp only [List.filter]
      cases p u
      · exact ih hrest
      · refine isMonoSorted_cons_iff_local.mpr ⟨ih hrest, fun v hv => ?_⟩
        exact hall v (List.mem_of_mem_filter hv)

private theorem isMonoSorted_finRange_aux : ∀ (n : Nat) (f : Fin n → Fin n),
    (∀ i j : Fin n, i.val < j.val → (f i).val < (f j).val) →
    ∀ xs : List (Fin n), IsMonoSorted xs = true → IsMonoSorted (xs.map f) = true := by
  intro n f hf xs hs
  induction xs with
  | nil => rfl
  | cons u rest ih =>
      obtain ⟨hrest, hall⟩ := isMonoSorted_cons_iff_local.mp hs
      simp only [List.map_cons]
      refine isMonoSorted_cons_iff_local.mpr ⟨ih hrest, fun w hw => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact hf u v (hall v hv)

private theorem isMonoSorted_finRange (n : Nat) : IsMonoSorted (List.finRange n) = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.finRange_succ]
      refine isMonoSorted_cons_iff_local.mpr ⟨?_, fun v hv => ?_⟩
      · have hmap : ∀ xs : List (Fin k), IsMonoSorted xs = true →
            IsMonoSorted (xs.map Fin.succ) = true := by
          intro xs hxs
          induction xs with
          | nil => rfl
          | cons u rest ihr =>
              obtain ⟨hr, hall⟩ := isMonoSorted_cons_iff_local.mp hxs
              simp only [List.map_cons]
              refine isMonoSorted_cons_iff_local.mpr ⟨ihr hr, fun w hw => ?_⟩
              obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
              exact Nat.succ_lt_succ (hall z hz)
        exact hmap (List.finRange k) ih
      · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
        exact Nat.zero_lt_succ z.val

/-- Convert a finite variable set `S : Finset (Fin n)` into its canonical multilinear monomial
`∏_{v ∈ S} x_v : Monomial n`. -/
def monoOfFinset {n : Nat} (S : Finset (Fin n)) : Monomial n :=
  ⟨(List.finRange n).filter (fun v => decide (v ∈ S)),
    isMonoSorted_filter _ (isMonoSorted_finRange n)⟩

/-- Extract the underlying finite set of variables `Finset (Fin n)` from a `Monomial n`. -/
def monoToFinset {n : Nat} (m : Monomial n) : Finset (Fin n) :=
  m.vars.toFinset

/-- Membership in `(monoOfFinset S).vars` agrees with membership in `S`. -/
@[simp] theorem mem_monoOfFinset_vars {n : Nat} (S : Finset (Fin n)) (v : Fin n) :
    v ∈ (monoOfFinset S).vars ↔ v ∈ S := by
  simp [monoOfFinset, List.mem_filter, List.mem_finRange]

/-- Membership in `monoToFinset m` agrees with membership in `m.vars`. -/
@[simp] theorem mem_monoToFinset {n : Nat} (m : Monomial n) (v : Fin n) :
    v ∈ monoToFinset m ↔ v ∈ m.vars := by
  simp [monoToFinset]

/-- Left inverse: `monoToFinset (monoOfFinset S) = S`. -/
@[simp] theorem monoToFinset_ofFinset {n : Nat} (S : Finset (Fin n)) :
    monoToFinset (monoOfFinset S) = S := by
  ext v
  simp

/-- Right inverse: `monoOfFinset (monoToFinset m) = m`. -/
@[simp] theorem monoOfFinset_toFinset {n : Nat} (m : Monomial n) :
    monoOfFinset (monoToFinset m) = m :=
  Monomial.ext_mem fun v => by simp

/-- Injectivity of `monoOfFinset`. -/
theorem monoOfFinset_injective {n : Nat} : Function.Injective (@monoOfFinset n) := by
  intro S T h
  have := congrArg monoToFinset h
  simpa using this

/-- Degree of `monoOfFinset S` equals `S.card`. -/
@[simp] theorem monoOfFinset_deg {n : Nat} (S : Finset (Fin n)) :
    (monoOfFinset S).deg = S.card := by
  have hnd : (monoOfFinset S).vars.Nodup := nodup_of_isMonoSorted (monoOfFinset S).sorted
  have hcard : (monoOfFinset S).vars.toFinset.card = (monoOfFinset S).vars.length :=
    List.toFinset_card_of_nodup hnd
  have hto : (monoOfFinset S).vars.toFinset = S := monoToFinset_ofFinset S
  rw [hto] at hcard
  exact hcard.symm

/-- Cardinality of `monoToFinset m` equals `m.deg`. -/
@[simp] theorem monoToFinset_card {n : Nat} (m : Monomial n) :
    (monoToFinset m).card = m.deg := by
  rw [← monoOfFinset_deg (monoToFinset m), monoOfFinset_toFinset]

/-- `monoToFinset` maps multilinear monomial multiplication to set union. -/
@[simp] theorem monoToFinset_mul {n : Nat} (m₁ m₂ : Monomial n) :
    monoToFinset (m₁.mul m₂) = monoToFinset m₁ ∪ monoToFinset m₂ := by
  ext v
  simp [Monomial.mem_mul]

/-- `monoOfFinset` maps set union to multilinear monomial multiplication. -/
@[simp] theorem monoOfFinset_union {n : Nat} (S T : Finset (Fin n)) :
    monoOfFinset (S ∪ T) = (monoOfFinset S).mul (monoOfFinset T) :=
  Monomial.ext_mem fun v => by simp [Monomial.mem_mul]

/-- `monoOfFinset ∅ = Monomial.one n`. -/
@[simp] theorem monoOfFinset_empty (n : Nat) :
    monoOfFinset (∅ : Finset (Fin n)) = Monomial.one n :=
  Monomial.ext_mem fun v => by simp [Monomial.one]

/-- `monoOfFinset {v} = Monomial.var v`. -/
@[simp] theorem monoOfFinset_singleton {n : Nat} (v : Fin n) :
    monoOfFinset ({v} : Finset (Fin n)) = Monomial.var v :=
  Monomial.ext_mem fun w => by simp [Monomial.var]

/-- `monoToFinset (Monomial.one n) = ∅`. -/
@[simp] theorem monoToFinset_one (n : Nat) :
    monoToFinset (Monomial.one n) = ∅ := by
  ext v; simp [Monomial.one]

/-- `monoToFinset (Monomial.var v) = {v}`. -/
@[simp] theorem monoToFinset_var {n : Nat} (v : Fin n) :
    monoToFinset (Monomial.var v) = {v} := by
  ext w; simp [Monomial.var]

/-- `evalLinearQ μ p` expressed as a `Finset` sum over all subsets `S : Finset (Fin n)`. -/
theorem evalLinearQ_eq_finset_sum {n : Nat} (μ : Monomial n → ℚ) (p : QMLPoly n) :
    evalLinearQ μ p = ∑ S : Finset (Fin n), p.coeff (monoOfFinset S) * μ (monoOfFinset S) := by
  rcases p with ⟨ts⟩
  induction ts with
  | nil =>
      simp [evalLinearQ, QMLPoly.coeff, ratSum]
  | cons mc rest ih =>
      rcases mc with ⟨m, c⟩
      have hhead : evalLinearQ μ ⟨(m, c) :: rest⟩ = c * μ m + evalLinearQ μ ⟨rest⟩ := by
        simp [evalLinearQ, ratSum]
      have hcoeff : ∀ S : Finset (Fin n),
          (QMLPoly.mk ((m, c) :: rest)).coeff (monoOfFinset S) =
            (if m = monoOfFinset S then c else 0) + (QMLPoly.mk rest).coeff (monoOfFinset S) := by
        intro S
        simp [QMLPoly.coeff, ratSum]
      rw [hhead, ih]
      have hsplit :
          (∑ S : Finset (Fin n),
            (QMLPoly.mk ((m, c) :: rest)).coeff (monoOfFinset S) * μ (monoOfFinset S)) =
          (∑ S : Finset (Fin n), (if m = monoOfFinset S then c else 0) * μ (monoOfFinset S)) +
            (∑ S : Finset (Fin n), (QMLPoly.mk rest).coeff (monoOfFinset S) * μ (monoOfFinset S)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hcoeff S, add_mul]
      rw [hsplit]
      congr 1
      have hite :
          (∑ S : Finset (Fin n), (if m = monoOfFinset S then c else 0) * μ (monoOfFinset S)) =
          ∑ S : Finset (Fin n), if S = monoToFinset m then c * μ m else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S = monoToFinset m
        · subst hS
          simp
        · have hne : m ≠ monoOfFinset S := fun heq => hS (by rw [heq]; simp)
          simp [hS, hne]
      rw [hite, Finset.sum_ite_eq']
      simp

/-- Bilinear `Finset` expansion of `evalLinearQ μ (p.mul q)`. -/
theorem evalLinearQ_mul_eq_finset_sum {n : Nat} (μ : Monomial n → ℚ) (p q : QMLPoly n) :
    evalLinearQ μ (p.mul q) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        p.coeff (monoOfFinset S) * q.coeff (monoOfFinset T) * μ (monoOfFinset (S ∪ T)) := by
  rw [evalLinearQ_eq_finset_sum]
  have hqterm_aux : ∀ (m₁ : Monomial n) (c₁ : ℚ) (U : Finset (Fin n)) (q' : QMLPoly n),
      ratSum q'.terms (fun mc₂ => if m₁.mul mc₂.1 = monoOfFinset U then c₁ * mc₂.2 else 0) =
        ∑ T : Finset (Fin n),
          if monoToFinset m₁ ∪ T = U then c₁ * q'.coeff (monoOfFinset T) else 0 := by
    intro m₁ c₁ U q'
    rcases q' with ⟨qs⟩
    induction qs with
    | nil =>
        simp [QMLPoly.coeff, ratSum]
    | cons mc₂ qrest ihq =>
        rcases mc₂ with ⟨m₂, c₂⟩
        simp only [ratSum_cons, ihq]
        have hqcoeff : ∀ T : Finset (Fin n),
            (QMLPoly.mk ((m₂, c₂) :: qrest)).coeff (monoOfFinset T) =
              (if m₂ = monoOfFinset T then c₂ else 0) +
                (QMLPoly.mk qrest).coeff (monoOfFinset T) := by
          intro T; simp [QMLPoly.coeff, ratSum]
        have hsplit :
            (∑ T : Finset (Fin n),
              if monoToFinset m₁ ∪ T = U then
                c₁ * (QMLPoly.mk ((m₂, c₂) :: qrest)).coeff (monoOfFinset T) else 0) =
            (∑ T : Finset (Fin n),
              if monoToFinset m₁ ∪ T = U then
                c₁ * (if m₂ = monoOfFinset T then c₂ else 0) else 0) +
            (∑ T : Finset (Fin n),
              if monoToFinset m₁ ∪ T = U then
                c₁ * (QMLPoly.mk qrest).coeff (monoOfFinset T) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [hqcoeff T, mul_add]
          split_ifs <;> ring
        rw [hsplit]
        congr 1
        have hsingle :
            (∑ T : Finset (Fin n),
              if monoToFinset m₁ ∪ T = U then
                c₁ * (if m₂ = monoOfFinset T then c₂ else 0) else 0) =
            ∑ T : Finset (Fin n),
              if T = monoToFinset m₂ then
                (if m₁.mul m₂ = monoOfFinset U then c₁ * c₂ else 0) else 0 := by
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases hT : T = monoToFinset m₂
          · subst hT
            have heq_u : (monoToFinset m₁ ∪ monoToFinset m₂ = U) ↔
                (m₁.mul m₂ = monoOfFinset U) := by
              constructor
              · intro h; rw [← h, monoOfFinset_union, monoOfFinset_toFinset, monoOfFinset_toFinset]
              · intro h; rw [← monoToFinset_mul, h, monoToFinset_ofFinset]
            by_cases hu : monoToFinset m₁ ∪ monoToFinset m₂ = U
            · simp [hu, heq_u.mp hu]
            · have hu' : m₁.mul m₂ ≠ monoOfFinset U := fun h => hu (heq_u.mpr h)
              simp [hu, hu']
          · have hne : m₂ ≠ monoOfFinset T := fun h => hT (by rw [h]; simp)
            simp [hT, hne]
        rw [hsingle, Finset.sum_ite_eq']
        simp
  have hmul : ∀ U : Finset (Fin n),
      (p.mul q).coeff (monoOfFinset U) =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          if S ∪ T = U then p.coeff (monoOfFinset S) * q.coeff (monoOfFinset T) else 0 := by
    intro U
    rcases p with ⟨ps⟩
    induction ps with
    | nil =>
        simp [QMLPoly.mul, QMLPoly.coeff, ratSum]
    | cons mc rest ih =>
        rcases mc with ⟨m₁, c₁⟩
        have hstep :
            (QMLPoly.mul ⟨(m₁, c₁) :: rest⟩ q).coeff (monoOfFinset U) =
              ratSum q.terms (fun mc₂ => if m₁.mul mc₂.1 = monoOfFinset U then c₁ * mc₂.2 else 0) +
              (QMLPoly.mul ⟨rest⟩ q).coeff (monoOfFinset U) := by
          simp only [QMLPoly.mul, List.flatMap_cons, QMLPoly.coeff, ratSum_append, ratSum_map]
        rw [hstep, hqterm_aux m₁ c₁ U q, ih]
        have hsplitS :
            (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
              if S ∪ T = U then
                (QMLPoly.mk ((m₁, c₁) :: rest)).coeff (monoOfFinset S) * q.coeff (monoOfFinset T)
              else 0) =
            (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
              if S ∪ T = U then
                (if m₁ = monoOfFinset S then c₁ else 0) * q.coeff (monoOfFinset T) else 0) +
            (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
              if S ∪ T = U then
                (QMLPoly.mk rest).coeff (monoOfFinset S) * q.coeff (monoOfFinset T) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ => ?_
          have hpc : (QMLPoly.mk ((m₁, c₁) :: rest)).coeff (monoOfFinset S) =
              (if m₁ = monoOfFinset S then c₁ else 0) + (QMLPoly.mk rest).coeff (monoOfFinset S) := by
            simp [QMLPoly.coeff, ratSum]
          rw [hpc, add_mul]
          split_ifs <;> ring
        rw [hsplitS]
        congr 1
        have hsingleS :
            (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
              if S ∪ T = U then
                (if m₁ = monoOfFinset S then c₁ else 0) * q.coeff (monoOfFinset T) else 0) =
            ∑ S : Finset (Fin n), if S = monoToFinset m₁ then
              (∑ T : Finset (Fin n),
                if monoToFinset m₁ ∪ T = U then c₁ * q.coeff (monoOfFinset T) else 0) else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hS : S = monoToFinset m₁
          · subst hS
            simp
          · have hne : m₁ ≠ monoOfFinset S := fun h => hS (by rw [h]; simp)
            simp [hS, hne]
        rw [hsingleS, Finset.sum_ite_eq']
        simp
  simp_rw [hmul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hpick :
      (∑ U : Finset (Fin n),
        (if S ∪ T = U then p.coeff (monoOfFinset S) * q.coeff (monoOfFinset T) else 0) *
          μ (monoOfFinset U)) =
      ∑ U : Finset (Fin n),
        if U = S ∪ T then
          p.coeff (monoOfFinset S) * q.coeff (monoOfFinset T) * μ (monoOfFinset (S ∪ T))
        else 0 := by
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : U = S ∪ T
    · subst hU; simp
    · have hU' : S ∪ T ≠ U := fun h => hU h.symm
      simp [hU, hU']
  rw [hpick, Finset.sum_ite_eq']
  simp

/-- Construct a `QMLPoly n` from a coefficient function `f : Finset (Fin n) → ℚ` supported on
subsets in `D : Finset (Finset (Fin n))`. -/
noncomputable def polyOfFinsetFn {n : Nat} (D : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → ℚ) : QMLPoly n :=
  ⟨D.toList.map fun S => (monoOfFinset S, f S)⟩

/-- Coefficient of `monoOfFinset S` in `polyOfFinsetFn D f`. -/
theorem polyOfFinsetFn_coeff {n : Nat} (D : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → ℚ) (S : Finset (Fin n)) :
    (polyOfFinsetFn D f).coeff (monoOfFinset S) = if S ∈ D then f S else 0 := by
  dsimp only [polyOfFinsetFn, QMLPoly.coeff]
  rw [ratSum_map]
  by_cases hS : S ∈ D
  · have hmem : S ∈ D.toList := Finset.mem_toList.mpr hS
    simp only [hS, ↓reduceIte]
    have hsingle := ratSum_single_nodup (xs := D.toList) (Finset.nodup_toList D) hmem
      (f := fun T => if monoOfFinset T = monoOfFinset S then f T else 0)
      (fun T _ hne => by
        have hne' : monoOfFinset T ≠ monoOfFinset S := fun h => hne (monoOfFinset_injective h)
        simp [hne'])
    simpa using hsingle
  · simp only [hS, ↓reduceIte]
    refine ratSum_zero_of_all fun T hT => ?_
    have hTD : T ∈ D := Finset.mem_toList.mp hT
    have hne : monoOfFinset T ≠ monoOfFinset S := fun h => hS (monoOfFinset_injective h ▸ hTD)
    simp [hne]

/-- Syntactic degree bound for `polyOfFinsetFn D f`. -/
theorem polyOfFinsetFn_maxDeg_le {n d : Nat} (D : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → ℚ) (hD : ∀ S ∈ D, S.card ≤ d) :
    (polyOfFinsetFn D f).maxDeg ≤ d := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc hmem _
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hmem
  simpa [monoOfFinset_deg] using hD S (Finset.mem_toList.mp hS)

/-- `polyOfFinsetFn` reconstructs any polynomial `p` up to `QMLPoly.Equiv` when `D` contains its
support (in particular for `D = Finset.univ`). -/
theorem polyOfFinsetFn_coeff_equiv {n : Nat} (p : QMLPoly n) :
    (polyOfFinsetFn Finset.univ (fun S => p.coeff (monoOfFinset S))).Equiv p := by
  intro m
  rw [← monoOfFinset_toFinset m, polyOfFinsetFn_coeff]
  simp

/-! ## Section 2: Knapsack Polynomial & Linear-Inequality Systems -/

/-- Sum of all Boolean variables `∑_{i : Fin n} x_i` as a degree-`≤ 1` `QMLPoly n`. -/
def sumVarsPoly (n : Nat) : QMLPoly n :=
  (List.finRange n).foldr (fun i acc => (QMLPoly.var i).add acc) (QMLPoly.zero n)

/-- The Knapsack polynomial `∑_{i : Fin n} x_i - b` over `ℚ`. -/
def knapsackPoly (n : Nat) (b : ℚ) : QMLPoly n :=
  (sumVarsPoly n).sub (QMLPoly.const n b)

/-- Half-integer target `k + 1 / 2 = (2k + 1) / 2` in `ℚ`. -/
def knapsackHalfInt (k : Nat) : ℚ := (k : ℚ) + 1 / 2

/-- Hamming weight `∑_{i : Fin n} [a i = true]` of a Boolean assignment `a : Assignment n`. -/
def assignWeight {n : Nat} (a : Assignment n) : Nat :=
  ((List.finRange n).filter (fun i => a i)).length

/-- `sumVarsPoly n` evaluates to `(assignWeight a : ℚ)` on every Boolean assignment `a`. -/
theorem sumVarsPoly_evalQ {n : Nat} (a : Assignment n) :
    (sumVarsPoly n).evalQ a = (assignWeight a : ℚ) := by
  dsimp only [sumVarsPoly, assignWeight]
  have hgen : ∀ xs : List (Fin n),
      (xs.foldr (fun i acc => (QMLPoly.var i).add acc) (QMLPoly.zero n)).evalQ a =
        ((xs.filter (fun i => a i)).length : ℚ) := by
    intro xs
    induction xs with
    | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
    | cons i rest ih =>
        simp only [List.foldr_cons, QMLPoly.evalQ_add, qmlPoly_evalQ_var_eq, ih, List.filter_cons]
        cases a i <;> simp [add_comm]
  exact hgen (List.finRange n)

/-- Evaluation of `p.sub q` on `a : Assignment n` equals `p.evalQ a - q.evalQ a`. -/
@[simp] theorem qmlPoly_evalQ_sub {n : Nat} (p q : QMLPoly n) (a : Assignment n) :
    (p.sub q).evalQ a = p.evalQ a - q.evalQ a := by
  dsimp only [QMLPoly.sub, QMLPoly.neg]
  rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale]
  ring

/-- Evaluation of `QMLPoly.ofMono m c` on `a : Assignment n` equals `c * monoEvalQ m a`. -/
@[simp] theorem qmlPoly_evalQ_ofMono {n : Nat} (m : Monomial n) (c : ℚ) (a : Assignment n) :
    (QMLPoly.ofMono m c).evalQ a = c * monoEvalQ m a := by
  by_cases hc : c = 0
  · subst hc; simp [QMLPoly.ofMono, QMLPoly.evalQ, ratSum]
  · simp [QMLPoly.ofMono, hc, QMLPoly.evalQ, ratSum]

/-- `knapsackPoly n b` evaluates to `(assignWeight a : ℚ) - b` on every Boolean assignment `a`. -/
theorem knapsackPoly_evalQ {n : Nat} (b : ℚ) (a : Assignment n) :
    (knapsackPoly n b).evalQ a = (assignWeight a : ℚ) - b := by
  dsimp only [knapsackPoly]
  rw [qmlPoly_evalQ_sub, sumVarsPoly_evalQ, QMLPoly.evalQ_const]

/-- `sumVarsPoly n` has syntactic degree at most `1`. -/
theorem sumVarsPoly_maxDeg_le (n : Nat) : (sumVarsPoly n).maxDeg ≤ 1 := by
  dsimp only [sumVarsPoly]
  induction (List.finRange n) with
  | nil => simp [QMLPoly.maxDeg, QMLPoly.zero]
  | cons i rest ih =>
      simp only [List.foldr_cons]
      exact le_trans (QMLPoly.maxDeg_add_le _ _) (max_le (qmlPoly_maxDeg_var_le i) ih)

/-- `knapsackPoly n b` has syntactic degree at most `1`. -/
theorem knapsackPoly_maxDeg_le (n : Nat) (b : ℚ) : (knapsackPoly n b).maxDeg ≤ 1 := by
  dsimp only [knapsackPoly, QMLPoly.sub, QMLPoly.neg]
  refine le_trans (QMLPoly.maxDeg_add_le _ _) (max_le (sumVarsPoly_maxDeg_le n) ?_)
  exact le_trans (QMLPoly.maxDeg_scale_le _ _) (by simp)

/-- For every half-integer `k + 1 / 2`, the Knapsack equation `∑ x_i = k + 1 / 2` has no `{0, 1}`
solution. -/
theorem knapsackHalfInt_unsat (n k : Nat) (a : Assignment n) :
    (knapsackPoly n (knapsackHalfInt k)).evalQ a ≠ 0 := by
  rw [knapsackPoly_evalQ, knapsackHalfInt]
  intro h
  have h2 : (2 * assignWeight a : ℚ) = (2 * k + 1 : ℚ) := by linarith
  have hnat : ((2 * assignWeight a : Nat) : ℚ) = ((2 * k + 1 : Nat) : ℚ) := by
    push_cast
    exact h2
  have heq : 2 * assignWeight a = 2 * k + 1 := Nat.cast_injective hnat
  omega

/-- Lower integer linear inequality `2 * ∑_{i < n} x_i ≥ 2k + 1` for Knapsack. -/
def knapsackLowerIneq (n k : Nat) : CPLineq n :=
  ⟨fun _ => 2, 2 * (k : Int) + 1⟩

/-- Upper integer linear inequality `-2 * ∑_{i < n} x_i ≥ -(2k + 1)` for Knapsack. -/
def knapsackUpperIneq (n k : Nat) : CPLineq n :=
  ⟨fun _ => -2, -(2 * (k : Int) + 1)⟩

/-- Two-inequality integer linear system `2 * ∑ x_i = 2k + 1` as a `PolySystem n`. -/
def knapsackPolySystem (n k : Nat) : PolySystem n :=
  [knapsackLowerIneq n k, knapsackUpperIneq n k]

/-- Evaluating `cpLineqToQMLPoly (knapsackLowerIneq n k)` matches `2 * knapsackPoly n (k + 1/2)`. -/
theorem cpLineqToQMLPoly_knapsackLower_equiv (n k : Nat) :
    (cpLineqToQMLPoly (knapsackLowerIneq n k)).Equiv
      ((knapsackPoly n (knapsackHalfInt k)).scale 2) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.evalQ_scale, knapsackPoly_evalQ, knapsackHalfInt]
  dsimp only [cpLineqToQMLPoly, knapsackLowerIneq]
  rw [QMLPoly.evalQ_add, QMLPoly.evalQ_const]
  have hsum :
      ((List.finRange n).foldr (fun i acc => ((QMLPoly.var i).scale ((2 : Int) : ℚ)).add acc)
        (QMLPoly.zero n)).evalQ a = 2 * (assignWeight a : ℚ) := by
    dsimp only [assignWeight]
    have hgen : ∀ xs : List (Fin n),
        (xs.foldr (fun i acc => ((QMLPoly.var i).scale ((2 : Int) : ℚ)).add acc)
          (QMLPoly.zero n)).evalQ a = 2 * ((xs.filter (fun i => a i)).length : ℚ) := by
      intro xs
      induction xs with
      | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
      | cons i rest ih =>
          simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
            qmlPoly_evalQ_var_eq, ih, List.filter_cons]
          cases a i
          · simp
          · simp; ring
    exact hgen (List.finRange n)
  rw [hsum]
  push_cast
  ring

/-- Evaluating `cpLineqToQMLPoly (knapsackUpperIneq n k)` matches `-2 * knapsackPoly n (k + 1/2)`. -/
theorem cpLineqToQMLPoly_knapsackUpper_equiv (n k : Nat) :
    (cpLineqToQMLPoly (knapsackUpperIneq n k)).Equiv
      ((knapsackPoly n (knapsackHalfInt k)).scale (-2)) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.evalQ_scale, knapsackPoly_evalQ, knapsackHalfInt]
  dsimp only [cpLineqToQMLPoly, knapsackUpperIneq]
  rw [QMLPoly.evalQ_add, QMLPoly.evalQ_const]
  have hsum :
      ((List.finRange n).foldr (fun i acc => ((QMLPoly.var i).scale ((-2 : Int) : ℚ)).add acc)
        (QMLPoly.zero n)).evalQ a = -2 * (assignWeight a : ℚ) := by
    dsimp only [assignWeight]
    have hgen : ∀ xs : List (Fin n),
        (xs.foldr (fun i acc => ((QMLPoly.var i).scale ((-2 : Int) : ℚ)).add acc)
          (QMLPoly.zero n)).evalQ a = -2 * ((xs.filter (fun i => a i)).length : ℚ) := by
      intro xs
      induction xs with
      | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
      | cons i rest ih =>
          simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
            qmlPoly_evalQ_var_eq, ih, List.filter_cons]
          cases a i
          · simp
          · simp; ring
    exact hgen (List.finRange n)
  rw [hsum]
  push_cast
  ring

/-- `knapsackPolySystem n k` has no `0/1` integer solution. -/
theorem knapsackPolySystem_no_intSol (n k : Nat) (a : Assignment n) :
    ¬ IntSol (knapsackPolySystem n k) a := by
  intro hsol
  have hlo : 0 ≤ (cpLineqToQMLPoly (knapsackLowerIneq n k)).evalQ a :=
    (cpLineqToQMLPoly_evalQ_nonneg_iff _ a).mpr (hsol _ (by simp [knapsackPolySystem]))
  have hhi : 0 ≤ (cpLineqToQMLPoly (knapsackUpperIneq n k)).evalQ a :=
    (cpLineqToQMLPoly_evalQ_nonneg_iff _ a).mpr (hsol _ (by simp [knapsackPolySystem]))
  rw [QMLPoly.evalQ_eq_of_equiv (cpLineqToQMLPoly_knapsackLower_equiv n k),
    QMLPoly.evalQ_scale] at hlo
  rw [QMLPoly.evalQ_eq_of_equiv (cpLineqToQMLPoly_knapsackUpper_equiv n k),
    QMLPoly.evalQ_scale] at hhi
  have hzero : (knapsackPoly n (knapsackHalfInt k)).evalQ a = 0 := by linarith
  exact knapsackHalfInt_unsat n k a hzero

/-! ## Section 3: Falling Factorials & Grigoriev's Symmetric Linear Functional `knapsackPE` -/

/-- Falling factorial `(x)_s = ∏_{j = 0}^{s - 1} (x - j)` over `ℚ`. -/
def fallingFact (x : ℚ) : Nat → ℚ
  | 0 => 1
  | s + 1 => fallingFact x s * (x - (s : ℚ))

/-- `fallingFact x 0 = 1`. -/
@[simp] theorem fallingFact_zero (x : ℚ) : fallingFact x 0 = 1 := rfl

/-- `fallingFact x (s + 1) = fallingFact x s * (x - s)`. -/
@[simp] theorem fallingFact_succ (x : ℚ) (s : Nat) :
    fallingFact x (s + 1) = fallingFact x s * (x - (s : ℚ)) := rfl

/-- For every `s ≤ n`, the falling factorial `(n)_s` is strictly positive in `ℚ`. -/
theorem fallingFact_nat_pos {n s : Nat} (hs : s ≤ n) : 0 < fallingFact (n : ℚ) s := by
  induction s with
  | zero => simp
  | succ s' ih =>
      rw [fallingFact_succ]
      have h1 : 0 < fallingFact (n : ℚ) s' := ih (by omega)
      have h2 : (0 : ℚ) < (n : ℚ) - (s' : ℚ) := by
        have hlt : (s' : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : s' < n)
        linarith
      exact mul_pos h1 h2

/-- For every `s ≤ n`, `fallingFact (n : ℚ) s ≠ 0`. -/
theorem fallingFact_nat_ne_zero {n s : Nat} (hs : s ≤ n) : fallingFact (n : ℚ) s ≠ 0 :=
  ne_of_gt (fallingFact_nat_pos hs)

/-- For `b = k + 1 / 2` and `t ≤ k + 1`, the falling factorial `(b)_t` is strictly positive. -/
theorem fallingFact_halfInt_pos {k t : Nat} (ht : t ≤ k + 1) :
    0 < fallingFact (knapsackHalfInt k) t := by
  induction t with
  | zero => simp
  | succ t' ih =>
      rw [fallingFact_succ]
      have h1 : 0 < fallingFact (knapsackHalfInt k) t' := ih (by omega)
      have h2 : (0 : ℚ) < knapsackHalfInt k - (t' : ℚ) := by
        dsimp only [knapsackHalfInt]
        have hle : (t' : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : t' ≤ k)
        linarith
      exact mul_pos h1 h2

/-- For `b = k + 1 / 2`, `k < n`, and `t ≤ n - k`, `(n - b)_t` is strictly positive. -/
theorem fallingFact_comp_halfInt_pos {n k t : Nat} (hk : k < n) (ht : t ≤ n - k) :
    0 < fallingFact ((n : ℚ) - knapsackHalfInt k) t := by
  induction t with
  | zero => simp
  | succ t' ih =>
      rw [fallingFact_succ]
      have h1 : 0 < fallingFact ((n : ℚ) - knapsackHalfInt k) t' := ih (by omega)
      have h2 : (0 : ℚ) < ((n : ℚ) - knapsackHalfInt k) - (t' : ℚ) := by
        dsimp only [knapsackHalfInt]
        have hle : ((k + t' + 1 : Nat) : ℚ) ≤ (n : ℚ) := by
          exact_mod_cast (by omega : k + t' + 1 ≤ n)
        push_cast at hle
        linarith
      exact mul_pos h1 h2

/-- Grigoriev's degree-`s` symmetric moment `(b)_s / (n)_s` over `ℚ`. -/
def knapsackMoment (n : Nat) (b : ℚ) (s : Nat) : ℚ :=
  fallingFact b s / fallingFact (n : ℚ) s

/-- `knapsackMoment n b 0 = 1`. -/
@[simp] theorem knapsackMoment_zero (n : Nat) (b : ℚ) : knapsackMoment n b 0 = 1 := by
  simp [knapsackMoment]

/-- Exact one-step recurrence for `knapsackMoment` when `s < n`. -/
theorem knapsackMoment_succ_mul {n s : Nat} (b : ℚ) (hs : s < n) :
    ((n - s : Nat) : ℚ) * knapsackMoment n b (s + 1) =
      (b - (s : ℚ)) * knapsackMoment n b s := by
  dsimp only [knapsackMoment]
  rw [fallingFact_succ b s, fallingFact_succ (n : ℚ) s]
  have hns : ((n - s : Nat) : ℚ) = (n : ℚ) - (s : ℚ) := by
    rw [Nat.cast_sub (le_of_lt hs)]
  have hne1 : fallingFact (n : ℚ) s ≠ 0 := fallingFact_nat_ne_zero (le_of_lt hs)
  have hne2 : (n : ℚ) - (s : ℚ) ≠ 0 := by
    have hlt : (s : ℚ) < (n : ℚ) := by exact_mod_cast hs
    linarith
  rw [hns]
  field_simp [hne1, hne2]

/-- Symmetric monomial moment table `x_S ↦ (b)_{|S|} / (n)_{|S|}` on `Monomial n`. -/
def knapsackMono (n : Nat) (b : ℚ) (m : Monomial n) : ℚ :=
  knapsackMoment n b m.deg

/-- Grigoriev's exact symmetric linear functional `knapsackPE n b` on `QMLPoly n`. -/
def knapsackPE (n : Nat) (b : ℚ) (p : QMLPoly n) : ℚ :=
  evalLinearQ (knapsackMono n b) p

/-- `knapsackPE n b` evaluates to `1` on the constant polynomial `1`. -/
@[simp] theorem knapsackPE_one (n : Nat) (b : ℚ) :
    knapsackPE n b (QMLPoly.one n) = 1 := by
  simp [knapsackPE, evalLinearQ_one, knapsackMono]

/-- `knapsackPE n b` evaluates to `0` on `0`. -/
@[simp] theorem knapsackPE_zero (n : Nat) (b : ℚ) :
    knapsackPE n b (QMLPoly.zero n) = 0 := by
  simp [knapsackPE, evalLinearQ, QMLPoly.zero, ratSum]

/-- `knapsackPE n b` respects `QMLPoly.Equiv`. -/
theorem knapsackPE_eq_of_equiv {n : Nat} {b : ℚ} {p q : QMLPoly n} (h : p.Equiv q) :
    knapsackPE n b p = knapsackPE n b q :=
  evalLinearQ_eq_of_equiv (knapsackMono n b) h

/-- `knapsackPE n b` is additive. -/
@[simp] theorem knapsackPE_add (n : Nat) (b : ℚ) (p q : QMLPoly n) :
    knapsackPE n b (p.add q) = knapsackPE n b p + knapsackPE n b q := by
  simp [knapsackPE, evalLinearQ_add]

/-- `knapsackPE n b` is homogeneous under scalar multiplication. -/
@[simp] theorem knapsackPE_scale (n : Nat) (b c : ℚ) (p : QMLPoly n) :
    knapsackPE n b (p.scale c) = c * knapsackPE n b p := by
  simp [knapsackPE, evalLinearQ_scale]

/-- `knapsackPE n b` evaluates to `c` on `QMLPoly.const n c`. -/
@[simp] theorem knapsackPE_const (n : Nat) (b c : ℚ) :
    knapsackPE n b (QMLPoly.const n c) = c := by
  simp [knapsackPE, knapsackMono]

/-- `knapsackPE n b` evaluates to `b / n` on every variable `x_v` (`0 < n`). -/
theorem knapsackPE_var {n : Nat} (b : ℚ) (v : Fin n) :
    knapsackPE n b (QMLPoly.var v) = b / (n : ℚ) := by
  simp [knapsackPE, evalLinearQ, QMLPoly.var, ratSum, knapsackMono, knapsackMoment,
    Monomial.deg, Monomial.var]

/-- `knapsackPE n b` evaluates on a single monomial `x_S` to `knapsackMoment n b m.deg`. -/
theorem knapsackPE_ofMono (n : Nat) (b : ℚ) (m : Monomial n) (c : ℚ) :
    knapsackPE n b (QMLPoly.ofMono m c) = c * knapsackMoment n b m.deg := by
  by_cases hc : c = 0
  · subst hc; simp [QMLPoly.ofMono, knapsackPE, evalLinearQ, ratSum]
  · simp [QMLPoly.ofMono, hc, knapsackPE, evalLinearQ, ratSum, knapsackMono]

/-! ## Section 4: Exact Knapsack Ideal Annihilation & Booleanity -/

/-- Exact monomial annihilation: for every multilinear monomial `m` with `m.deg < n`,
`knapsackPE n b (m · (∑_{i < n} x_i - b)) = 0`. -/
theorem knapsackPE_annihilates_mono {n : Nat} (b : ℚ) (m : Monomial n) (hm : m.deg < n) :
    knapsackPE n b ((QMLPoly.ofMono m 1).mul (knapsackPoly n b)) = 0 := by
  dsimp only [knapsackPoly, QMLPoly.sub, QMLPoly.neg]
  have hdist : ((QMLPoly.ofMono m 1).mul ((sumVarsPoly n).add ((QMLPoly.const n b).scale (-1)))).Equiv
      (((QMLPoly.ofMono m 1).mul (sumVarsPoly n)).add
        (((QMLPoly.ofMono m 1).mul (QMLPoly.const n b)).scale (-1))) := by
    refine (QMLPoly.mul_add_equiv _ _ _).trans ?_
    exact QMLPoly.equiv_add (QMLPoly.Equiv.refl _) (QMLPoly.mul_scale_equiv _ _ _)
  rw [knapsackPE_eq_of_equiv hdist, knapsackPE_add, knapsackPE_scale]
  have hconst_mul : ((QMLPoly.ofMono m 1).mul (QMLPoly.const n b)).Equiv (QMLPoly.ofMono m b) := by
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_const, qmlPoly_evalQ_ofMono, qmlPoly_evalQ_ofMono]
    ring
  rw [knapsackPE_eq_of_equiv hconst_mul, knapsackPE_ofMono]
  have hsum_eval :
      knapsackPE n b ((QMLPoly.ofMono m 1).mul (sumVarsPoly n)) =
        ∑ i : Fin n, knapsackMoment n b ((monoToFinset m ∪ {i}).card) := by
    dsimp only [sumVarsPoly]
    have hgen : ∀ xs : List (Fin n),
        knapsackPE n b
          ((QMLPoly.ofMono m 1).mul
            (xs.foldr (fun i acc => (QMLPoly.var i).add acc) (QMLPoly.zero n))) =
          ratSum xs (fun i => knapsackMoment n b ((monoToFinset m ∪ {i}).card)) := by
      intro xs
      induction xs with
      | nil =>
          simp only [List.foldr_nil, ratSum_nil]
          have hz : ((QMLPoly.ofMono m 1).mul (QMLPoly.zero n)).Equiv (QMLPoly.zero n) := by
            refine qmlPoly_equiv_of_forall_eval fun a => ?_
            rw [QMLPoly.evalQ_mul]
            simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
          rw [knapsackPE_eq_of_equiv hz, knapsackPE_zero]
      | cons i rest ih =>
          simp only [List.foldr_cons, ratSum_cons]
          rw [knapsackPE_eq_of_equiv (QMLPoly.mul_add_equiv _ _ _), knapsackPE_add, ih]
          congr 1
          have hm1 : ((QMLPoly.ofMono m 1).mul (QMLPoly.var i)).Equiv
              (QMLPoly.ofMono (m.mul (Monomial.var i)) 1) := by
            refine qmlPoly_equiv_of_forall_eval fun a => ?_
            rw [QMLPoly.evalQ_mul, qmlPoly_evalQ_ofMono, qmlPoly_evalQ_ofMono, monoEvalQ_mul]
            have hv : (QMLPoly.var i).evalQ a = monoEvalQ (Monomial.var i) a := by
              simp [QMLPoly.var, QMLPoly.evalQ, ratSum]
            rw [hv]
            ring
          rw [knapsackPE_eq_of_equiv hm1, knapsackPE_ofMono, one_mul, ← monoToFinset_card,
            monoToFinset_mul, monoToFinset_var]
    rw [hgen (List.finRange n)]
    have htofin : ∀ xs : List (Fin n), xs.Nodup →
        ratSum xs (fun i => knapsackMoment n b ((monoToFinset m ∪ {i}).card)) =
          ∑ i ∈ xs.toFinset, knapsackMoment n b ((monoToFinset m ∪ {i}).card) := by
      intro xs hnd
      induction xs with
      | nil => simp [ratSum]
      | cons x rest ih =>
          obtain ⟨hx, hr⟩ := List.nodup_cons.mp hnd
          rw [ratSum_cons, List.toFinset_cons, Finset.sum_insert (by simp [hx]), ih hr]
    rw [htofin (List.finRange n) (List.nodup_finRange n)]
    have hfin : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
      ext v; simp [List.mem_finRange]
    rw [hfin]
  rw [hsum_eval]
  let S := monoToFinset m
  have hScard : S.card = m.deg := monoToFinset_card m
  have hsplit :
      (∑ i : Fin n, knapsackMoment n b ((S ∪ {i}).card)) =
        (∑ i ∈ S, knapsackMoment n b ((S ∪ {i}).card)) +
          (∑ i ∈ Finset.univ \ S, knapsackMoment n b ((S ∪ {i}).card)) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1
    ext i; simp [Classical.em]
  rw [hsplit]
  have hin : (∑ i ∈ S, knapsackMoment n b ((S ∪ {i}).card)) =
      (m.deg : ℚ) * knapsackMoment n b m.deg := by
    have hc : ∀ i ∈ S, knapsackMoment n b ((S ∪ {i}).card) = knapsackMoment n b m.deg := by
      intro i hi
      have hu : S ∪ {i} = S := by ext x; simp; intro h; subst h; exact hi
      rw [hu, hScard]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hScard]
  have hout : (∑ i ∈ Finset.univ \ S, knapsackMoment n b ((S ∪ {i}).card)) =
      ((n - m.deg : Nat) : ℚ) * knapsackMoment n b (m.deg + 1) := by
    have hc : ∀ i ∈ Finset.univ \ S,
        knapsackMoment n b ((S ∪ {i}).card) = knapsackMoment n b (m.deg + 1) := by
      intro i hi
      have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hu : (S ∪ {i}).card = S.card + 1 := by
        rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hni]
      rw [hu, hScard]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hcard_sdiff : (Finset.univ \ S).card = n - m.deg := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
    rw [hcard_sdiff]
  rw [hin, hout, knapsackMoment_succ_mul b hm]
  ring

/-- **Exact Knapsack Ideal Annihilation (`knapsackPE_annihilates_knapsack_eq`):**
for every polynomial `r : QMLPoly n` with `r.maxDeg < n`,
`knapsackPE n b (r · (∑_{i < n} x_i - b)) = 0`. -/
theorem knapsackPE_annihilates_knapsack_eq {n : Nat} (b : ℚ) (r : QMLPoly n) (hr : r.maxDeg < n) :
    knapsackPE n b (r.mul (knapsackPoly n b)) = 0 := by
  have heq : r.Equiv (polyOfFinsetFn Finset.univ (fun S => r.coeff (monoOfFinset S))) :=
    (polyOfFinsetFn_coeff_equiv r).symm
  rw [knapsackPE_eq_of_equiv (QMLPoly.equiv_mul heq (QMLPoly.Equiv.refl _))]
  dsimp only [polyOfFinsetFn]
  have hgen : ∀ (xs : List (Finset (Fin n))),
      (∀ S ∈ xs, r.coeff (monoOfFinset S) ≠ 0 → S.card < n) →
      knapsackPE n b
        ((QMLPoly.mk (xs.map fun S => (monoOfFinset S, r.coeff (monoOfFinset S)))).mul
          (knapsackPoly n b)) = 0 := by
    intro xs hxs
    induction xs with
    | nil =>
        have hz : ((QMLPoly.zero n).mul (knapsackPoly n b)).Equiv (QMLPoly.zero n) := by
          refine qmlPoly_equiv_of_forall_eval fun a => ?_
          rw [QMLPoly.evalQ_mul]
          simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
        simpa [QMLPoly.zero] using (knapsackPE_eq_of_equiv hz).trans (knapsackPE_zero n b)
    | cons S rest ih =>
        have hsplit :
            (QMLPoly.mk ((monoOfFinset S, r.coeff (monoOfFinset S)) ::
              rest.map (fun T => (monoOfFinset T, r.coeff (monoOfFinset T))))).Equiv
            (((QMLPoly.ofMono (monoOfFinset S) 1).scale (r.coeff (monoOfFinset S))).add
              (QMLPoly.mk (rest.map (fun T => (monoOfFinset T, r.coeff (monoOfFinset T)))))) := by
          refine qmlPoly_equiv_of_forall_eval fun a => ?_
          rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, qmlPoly_evalQ_ofMono]
          simp [QMLPoly.evalQ, ratSum]
        rw [List.map_cons,
          knapsackPE_eq_of_equiv (QMLPoly.equiv_mul hsplit (QMLPoly.Equiv.refl _)),
          knapsackPE_eq_of_equiv (QMLPoly.add_mul_equiv _ _ _),
          knapsackPE_add,
          knapsackPE_eq_of_equiv (QMLPoly.scale_mul_equiv _ _ _),
          knapsackPE_scale]
        have htail : knapsackPE n b
            ((QMLPoly.mk (rest.map (fun T => (monoOfFinset T, r.coeff (monoOfFinset T))))).mul
              (knapsackPoly n b)) = 0 :=
          ih (fun T hT => hxs T (List.mem_cons_of_mem _ hT))
        rw [htail, add_zero]
        by_cases hc : r.coeff (monoOfFinset S) = 0
        · rw [hc, zero_mul]
        · have hdeg : (monoOfFinset S).deg < n := by
            rw [monoOfFinset_deg]
            exact hxs S List.mem_cons_self hc
          rw [knapsackPE_annihilates_mono b (monoOfFinset S) hdeg, mul_zero]
  refine hgen Finset.univ.toList fun S _ hne => ?_
  have hle := QMLPoly.deg_le_maxDeg_of_coeff_ne_zero (p := r) (m := monoOfFinset S) hne
  rw [monoOfFinset_deg] at hle
  omega

/-- Booleanity annihilation: in `QMLPoly n` (where `x_i² = x_i` identically),
`knapsackPE n b (r · (x_i · x_i - x_i)) = 0` for every `r : QMLPoly n` and `i : Fin n`. -/
theorem knapsackPE_annihilates_bool_axiom {n : Nat} (b : ℚ) (r : QMLPoly n) (i : Fin n) :
    knapsackPE n b (r.mul (((QMLPoly.var i).mul (QMLPoly.var i)).sub (QMLPoly.var i))) = 0 := by
  have hz : (r.mul (((QMLPoly.var i).mul (QMLPoly.var i)).sub (QMLPoly.var i))).Equiv
      (QMLPoly.zero n) := by
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [QMLPoly.evalQ_mul, qmlPoly_evalQ_sub, QMLPoly.evalQ_mul, qmlPoly_evalQ_var_eq]
    cases a i <;> simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
  rw [knapsackPE_eq_of_equiv hz, knapsackPE_zero]

/-! ## Section 5: Exact Alternating Junta Formula & Laurent–Grigoriev Positivity -/

/-- Alternating binomial sum `∑_{l = 0}^s (-1)^l C(s, l) · knapsackMoment n b (a + l)`. -/
def knapsackAltSum (n : Nat) (b : ℚ) (a s : Nat) : ℚ :=
  ∑ l ∈ Finset.range (s + 1), (-1 : ℚ) ^ l * (Nat.choose s l : ℚ) * knapsackMoment n b (a + l)

/-- Pascal recurrence for `knapsackAltSum`: `F(a, s + 1) = F(a, s) - F(a + 1, s)`. -/
theorem knapsackAltSum_succ (n : Nat) (b : ℚ) (a s : Nat) :
    knapsackAltSum n b a (s + 1) = knapsackAltSum n b a s - knapsackAltSum n b (a + 1) s := by
  dsimp only [knapsackAltSum]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_zero]
  have hstep :
      (∑ l ∈ Finset.range (s + 1),
        (-1 : ℚ) ^ (l + 1) * (Nat.choose (s + 1) (l + 1) : ℚ) * knapsackMoment n b (a + (l + 1))) =
      (∑ l ∈ Finset.range (s + 1),
        (-1 : ℚ) ^ (l + 1) * (Nat.choose s (l + 1) : ℚ) * knapsackMoment n b (a + (l + 1))) -
      (∑ l ∈ Finset.range (s + 1),
        (-1 : ℚ) ^ l * (Nat.choose s l : ℚ) * knapsackMoment n b (a + 1 + l)) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, show a + (l + 1) = a + 1 + l by omega]
    ring
  rw [hstep]
  have hshift :
      knapsackMoment n b a +
        (∑ l ∈ Finset.range (s + 1),
          (-1 : ℚ) ^ (l + 1) * (Nat.choose s (l + 1) : ℚ) * knapsackMoment n b (a + (l + 1))) =
      ∑ l ∈ Finset.range (s + 1),
        (-1 : ℚ) ^ l * (Nat.choose s l : ℚ) * knapsackMoment n b (a + l) := by
    rw [Finset.sum_range_succ (fun l =>
      (-1 : ℚ) ^ (l + 1) * (Nat.choose s (l + 1) : ℚ) * knapsackMoment n b (a + (l + 1)))]
    have hzero : Nat.choose s (s + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)
    rw [hzero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (fun l =>
      (-1 : ℚ) ^ l * (Nat.choose s l : ℚ) * knapsackMoment n b (a + l))]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_zero]
    ring
  linarith

/-- **Closed Form for `knapsackAltSum` (`knapsackAltSum_closed_form`):**
for all `a + s ≤ n`,
`∑_{l = 0}^s (-1)^l C(s, l) (b)_{a + l} / (n)_{a + l} = (b)_a (n - b)_s / (n)_{a + s}`. -/
theorem knapsackAltSum_closed_form {n a s : Nat} (b : ℚ) (h : a + s ≤ n) :
    knapsackAltSum n b a s =
      fallingFact b a * fallingFact ((n : ℚ) - b) s / fallingFact (n : ℚ) (a + s) := by
  induction s generalizing a with
  | zero =>
      simp [knapsackAltSum, knapsackMoment]
  | succ s' ih =>
      rw [knapsackAltSum_succ]
      rw [ih (a := a) (by omega), ih (a := a + 1) (by omega)]
      rw [show a + 1 + s' = a + s' + 1 by omega, show a + (s' + 1) = a + s' + 1 by omega]
      rw [fallingFact_succ b a, fallingFact_succ ((n : ℚ) - b) s', fallingFact_succ (n : ℚ) (a + s')]
      have hne1 : fallingFact (n : ℚ) (a + s') ≠ 0 := fallingFact_nat_ne_zero (by omega)
      have hne2 : (n : ℚ) - ((a + s' : Nat) : ℚ) ≠ 0 := by
        have hlt : ((a + s' : Nat) : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : a + s' < n)
        linarith
      field_simp [hne1, hne2]
      push_cast
      ring

/-- Multilinear junta polynomial `∏_{i ∈ A} x_i · ∏_{j ∈ B} (1 - x_j)` as a `QMLPoly n`. -/
noncomputable def juntaQMLPoly {n : Nat} (A B : Finset (Fin n)) : QMLPoly n :=
  B.toList.foldr
    (fun j acc => ((QMLPoly.one n).sub (QMLPoly.var j)).mul acc)
    (QMLPoly.ofMono (monoOfFinset A) 1)

/-- Exact inclusion-exclusion expansion of `knapsackPE n b (juntaQMLPoly A B)` for disjoint `A, B`. -/
theorem knapsackPE_junta_exact {n : Nat} (b : ℚ) (A B : Finset (Fin n)) (hd : Disjoint A B) :
    knapsackPE n b (juntaQMLPoly A B) =
      fallingFact b A.card * fallingFact ((n : ℚ) - b) B.card /
        fallingFact (n : ℚ) (A.card + B.card) := by
  have hexp : ∀ (bs : List (Fin n)) (A₀ : Finset (Fin n)),
      bs.Nodup → (∀ j ∈ bs, j ∉ A₀) →
      knapsackPE n b
        (bs.foldr (fun j acc => ((QMLPoly.one n).sub (QMLPoly.var j)).mul acc)
          (QMLPoly.ofMono (monoOfFinset A₀) 1)) =
        knapsackAltSum n b A₀.card bs.length := by
    intro bs
    induction bs with
    | nil =>
        intro A₀ _ _
        simp [knapsackPE_ofMono, knapsackAltSum]
    | cons j rest ih =>
        intro A₀ hnd hdisj
        obtain ⟨hj_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
        have hj_notA : j ∉ A₀ := hdisj j List.mem_cons_self
        have hrest_disj : ∀ w ∈ rest, w ∉ A₀ := fun w hw => hdisj w (List.mem_cons_of_mem _ hw)
        let P := rest.foldr (fun w acc => ((QMLPoly.one n).sub (QMLPoly.var w)).mul acc)
          (QMLPoly.ofMono (monoOfFinset A₀) 1)
        have hstep : (((QMLPoly.one n).sub (QMLPoly.var j)).mul P).Equiv
            (P.add (((QMLPoly.var j).mul P).scale (-1))) := by
          refine qmlPoly_equiv_of_forall_eval fun a => ?_
          rw [QMLPoly.evalQ_mul, qmlPoly_evalQ_sub, QMLPoly.evalQ_one, QMLPoly.evalQ_add,
            QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
          ring
        have hcomm : ((QMLPoly.var j).mul P).Equiv
            (rest.foldr (fun w acc => ((QMLPoly.one n).sub (QMLPoly.var w)).mul acc)
              (QMLPoly.ofMono (monoOfFinset (insert j A₀)) 1)) := by
          refine qmlPoly_equiv_of_forall_eval fun a => ?_
          dsimp only [P]
          have hpull : ∀ (ys : List (Fin n)) (base : QMLPoly n),
              ((QMLPoly.var j).mul
                (ys.foldr (fun w acc => ((QMLPoly.one n).sub (QMLPoly.var w)).mul acc) base)).evalQ a =
              (ys.foldr (fun w acc => ((QMLPoly.one n).sub (QMLPoly.var w)).mul acc)
                ((QMLPoly.var j).mul base)).evalQ a := by
            intro ys base
            induction ys with
            | nil => rfl
            | cons w ws ihw =>
                simp only [List.foldr_cons, QMLPoly.evalQ_mul] at ihw ⊢
                rw [← ihw]
                ring
          rw [hpull]
          have hbase : ((QMLPoly.var j).mul (QMLPoly.ofMono (monoOfFinset A₀) 1)).Equiv
              (QMLPoly.ofMono (monoOfFinset (insert j A₀)) 1) := by
            refine qmlPoly_equiv_of_forall_eval fun a' => ?_
            have hins : monoOfFinset (insert j A₀) = (Monomial.var j).mul (monoOfFinset A₀) := by
              rw [← Finset.singleton_union, monoOfFinset_union, monoOfFinset_singleton]
            rw [hins, QMLPoly.evalQ_mul, qmlPoly_evalQ_ofMono, qmlPoly_evalQ_ofMono, monoEvalQ_mul]
            have hv : (QMLPoly.var j).evalQ a' = monoEvalQ (Monomial.var j) a' := by
              simp [QMLPoly.var, QMLPoly.evalQ, ratSum]
            rw [hv]
            ring
          have hfold_eq : ∀ (ys : List (Fin n)) (b₁ b₂ : QMLPoly n), b₁.Equiv b₂ →
              (ys.foldr (fun w acc => ((QMLPoly.one n).sub (QMLPoly.var w)).mul acc) b₁).evalQ a =
              (ys.foldr (fun w acc => ((QMLPoly.one n).sub (QMLPoly.var w)).mul acc) b₂).evalQ a := by
            intro ys b₁ b₂ hb
            induction ys with
            | nil => exact QMLPoly.evalQ_eq_of_equiv hb a
            | cons w ws ihw =>
                simp only [List.foldr_cons, QMLPoly.evalQ_mul, ihw]
          exact hfold_eq rest _ _ hbase
        simp only [List.foldr_cons, List.length_cons]
        rw [knapsackPE_eq_of_equiv hstep, knapsackPE_add, knapsackPE_scale,
          knapsackPE_eq_of_equiv hcomm]
        rw [ih A₀ hrest_nd hrest_disj,
          ih (insert j A₀) hrest_nd (fun w hw => by
            simp only [Finset.mem_insert, not_or]
            exact ⟨fun heq => hj_nin (heq ▸ hw), hrest_disj w hw⟩)]
        rw [Finset.card_insert_of_notMem hj_notA, knapsackAltSum_succ]
        ring
  dsimp only [juntaQMLPoly]
  rw [hexp B.toList A (Finset.nodup_toList B) (fun j hj =>
    Finset.disjoint_right.mp hd (Finset.mem_toList.mp hj))]
  rw [Finset.length_toList]
  have hle : A.card + B.card ≤ n := by
    have hu : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hd
    rw [← hu]
    exact le_trans (Finset.card_le_univ _) (by simp)
  exact knapsackAltSum_closed_form b hle

/-- Strict positivity of `knapsackPE n (k + 1 / 2)` on every disjoint junta `A, B` with
`|A| ≤ k + 1` and `|B| ≤ n - k`. -/
theorem knapsackPE_junta_pos {n k : Nat} (hk : k < n) (A B : Finset (Fin n)) (hd : Disjoint A B)
    (hA : A.card ≤ k + 1) (hB : B.card ≤ n - k) :
    0 < knapsackPE n (knapsackHalfInt k) (juntaQMLPoly A B) := by
  rw [knapsackPE_junta_exact _ A B hd]
  have hle : A.card + B.card ≤ n := by
    have hu : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hd
    rw [← hu]
    exact le_trans (Finset.card_le_univ _) (by simp)
  exact div_pos
    (mul_pos (fallingFact_halfInt_pos hA) (fallingFact_comp_halfInt_pos hk hB))
    (fallingFact_nat_pos hle)

/-! ## Section 6: Knapsack & PolySystem `SoS` Refutations and Pseudo-Expectation Duality -/

/-- Weighted square sum `∑ c_i q_i^2` over `QMLPoly n`. -/
def sqTermsPoly {n : Nat} (sqTerms : List (SoSSquareTerm n)) : QMLPoly n :=
  sqTerms.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)

/-- Maximum degree `2 * q_i.maxDeg` across a list of `SoSSquareTerm n`. -/
def sqTermsDegree {n : Nat} (sqTerms : List (SoSSquareTerm n)) : Nat :=
  sqTerms.foldl (fun d t => max d (2 * t.poly.maxDeg)) 0

/-- `sqTermsDegree sqTerms ≤ B` iff every `t ∈ sqTerms` has `2 * t.poly.maxDeg ≤ B`. -/
theorem sqTermsDegree_le_iff {n : Nat} (sqTerms : List (SoSSquareTerm n)) (B : Nat) :
    sqTermsDegree sqTerms ≤ B ↔ ∀ t ∈ sqTerms, 2 * t.poly.maxDeg ≤ B := by
  dsimp only [sqTermsDegree]
  have hgen : ∀ (ts : List (SoSSquareTerm n)) (init : Nat),
      ts.foldl (fun d t => max d (2 * t.poly.maxDeg)) init ≤ B ↔
        init ≤ B ∧ ∀ t ∈ ts, 2 * t.poly.maxDeg ≤ B := by
    intro ts
    induction ts with
    | nil => intro init; simp
    | cons t rest ih =>
        intro init
        simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp, and_assoc]
  simpa using hgen sqTerms 0

/-- Static Sum-of-Squares / Positivstellensatz refutation of the Knapsack equation
`∑_{i < n} x_i - b = 0` over `{0, 1}^n`:
`∑ c_i q_i^2 + idealMult · (∑ x_i - b) ≡ -1` (modulo `x_i² = x_i`). -/
structure KnapsackSoSRefutation (n : Nat) (b : ℚ) where
  -- Nonnegative-weighted square terms `c_i * q_i^2`.
  sqTerms : List (SoSSquareTerm n)
  -- Arbitrary rational multilinear multiplier `r` for the Knapsack equation `∑ x_i - b = 0`.
  idealMult : QMLPoly n
  -- Multilinear refutation identity `∑ c_i q_i^2 + r * (∑ x_i - b) ≡ -1`.
  refutes :
    ((sqTermsPoly sqTerms).add (idealMult.mul (knapsackPoly n b))).Equiv (QMLPoly.const n (-1))

/-- Degree of a `KnapsackSoSRefutation`: `max (max_i 2 * deg(q_i)) (deg(r) + 1)`
(or `max_i 2 * deg(q_i)` when `r` has no terms). -/
def KnapsackSoSRefutation.degree {n : Nat} {b : ℚ} (π : KnapsackSoSRefutation n b) : Nat :=
  max (sqTermsDegree π.sqTerms)
    (if π.idealMult.terms = [] then 0 else π.idealMult.maxDeg + 1)

/-- Raw monomial term count across all square factors and `idealMult`. -/
def KnapsackSoSRefutation.termCount {n : Nat} {b : ℚ} (π : KnapsackSoSRefutation n b) : Nat :=
  (π.sqTerms.foldl (fun s t => s + t.poly.terms.length) 0) + π.idealMult.terms.length

/-- Distinct-monomial size across all square factors and `idealMult`. -/
def KnapsackSoSRefutation.monomialSize {n : Nat} {b : ℚ} (π : KnapsackSoSRefutation n b) : Nat :=
  (π.sqTerms.foldl (fun s t => s + t.poly.distinctMonoCount) 0) + π.idealMult.distinctMonoCount

/-- Total proof size of a `KnapsackSoSRefutation`. -/
def KnapsackSoSRefutation.size {n : Nat} {b : ℚ} (π : KnapsackSoSRefutation n b) : Nat :=
  π.sqTerms.length + 1 + π.termCount

/-- `monomialSize ≤ termCount` for every `KnapsackSoSRefutation`. -/
theorem KnapsackSoSRefutation.monomialSize_le_termCount {n : Nat} {b : ℚ}
    (π : KnapsackSoSRefutation n b) : π.monomialSize ≤ π.termCount := by
  dsimp only [KnapsackSoSRefutation.monomialSize, KnapsackSoSRefutation.termCount]
  exact Nat.add_le_add
    (foldl_add_le_of_le π.sqTerms (fun t => t.poly.distinctMonoCount) (fun t => t.poly.terms.length)
      (fun t _ => t.poly.distinctMonoCount_le_length))
    π.idealMult.distinctMonoCount_le_length

/-- `monomialSize ≤ size` for every `KnapsackSoSRefutation`. -/
theorem KnapsackSoSRefutation.monomialSize_le_size {n : Nat} {b : ℚ}
    (π : KnapsackSoSRefutation n b) : π.monomialSize ≤ π.size := by
  have h1 := π.monomialSize_le_termCount
  dsimp only [KnapsackSoSRefutation.size]
  omega

/-- Soundness of `KnapsackSoSRefutation`: existence of a refutation implies `∑ x_i = b` has no
`{0, 1}^n` solution. -/
theorem KnapsackSoSRefutation.sound {n : Nat} {b : ℚ} (π : KnapsackSoSRefutation n b)
    (a : Assignment n) : (knapsackPoly n b).evalQ a ≠ 0 := by
  intro hzero
  have hval := QMLPoly.evalQ_eq_of_equiv π.refutes a
  rw [QMLPoly.evalQ_add, QMLPoly.evalQ_mul, hzero, mul_zero, add_zero, QMLPoly.evalQ_const] at hval
  have hsq : 0 ≤ (sqTermsPoly π.sqTerms).evalQ a := by
    dsimp only [sqTermsPoly]
    induction π.sqTerms with
    | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
    | cons t rest ih =>
        simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
        exact add_nonneg (mul_nonneg t.coeff_nonneg (mul_self_nonneg _)) ih
  linarith

/-- Weighted square-multiplied linear-inequality axiom `coeff * mult^2 * cpLineqToQMLPoly ineq`. -/
structure PolySoSAxiomTerm (n : Nat) where
  -- Nonnegative rational weight.
  coeff : ℚ
  -- Proof that `coeff` is nonnegative.
  coeff_nonneg : 0 ≤ coeff
  -- Multiplier polynomial whose square multiplies the inequality polynomial.
  mult : QMLPoly n
  -- Linear inequality axiom `ineq ∈ P`.
  ineq : CPLineq n

/-- Combined polynomial `∑ c_i q_i^2 + ∑ d_j r_j^2 * cpLineqToQMLPoly l_j` for a `PolySystem n`. -/
def polySoSCombPoly {n : Nat} (sqTerms : List (SoSSquareTerm n))
    (axTerms : List (PolySoSAxiomTerm n)) : QMLPoly n :=
  (sqTermsPoly sqTerms).add
    (axTerms.foldr
      (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
      (QMLPoly.zero n))

/-- Degree of a `PolySoSRefutation`: `max (max_i 2 * deg(q_i)) (max_j (2 * deg(r_j) + 1))`. -/
def polySoSDegree {n : Nat} (sqTerms : List (SoSSquareTerm n))
    (axTerms : List (PolySoSAxiomTerm n)) : Nat :=
  max (sqTermsDegree sqTerms)
    (axTerms.foldl (fun d t => max d (2 * t.mult.maxDeg + 1)) 0)

/-- Static Sum-of-Squares refutation of an arbitrary integer linear inequality system
`P : PolySystem n`. -/
structure PolySoSRefutation {n : Nat} (P : PolySystem n) where
  -- Nonnegative-weighted square terms `c_i * q_i^2`.
  sqTerms : List (SoSSquareTerm n)
  -- Nonnegative-weighted square-axiom terms `d_j * r_j^2 * cpLineqToQMLPoly l_j`.
  axTerms : List (PolySoSAxiomTerm n)
  -- Every referenced linear inequality belongs to `P`.
  ineqs_valid : ∀ t ∈ axTerms, t.ineq ∈ P
  -- Refutation identity `∑ c_i q_i^2 + ∑ d_j r_j^2 l_j ≡ -1`.
  refutes : (polySoSCombPoly sqTerms axTerms).Equiv (QMLPoly.const n (-1))

/-- Degree of a `PolySoSRefutation P`. -/
def PolySoSRefutation.degree {n : Nat} {P : PolySystem n} (π : PolySoSRefutation P) : Nat :=
  polySoSDegree π.sqTerms π.axTerms

/-- Raw term count across all square factors and axiom multipliers of a `PolySoSRefutation P`. -/
def PolySoSRefutation.termCount {n : Nat} {P : PolySystem n} (π : PolySoSRefutation P) : Nat :=
  (π.sqTerms.foldl (fun s t => s + t.poly.terms.length) 0) +
    (π.axTerms.foldl (fun s t => s + t.mult.terms.length) 0)

/-- Distinct-monomial size of a `PolySoSRefutation P`. -/
def PolySoSRefutation.monomialSize {n : Nat} {P : PolySystem n} (π : PolySoSRefutation P) : Nat :=
  (π.sqTerms.foldl (fun s t => s + t.poly.distinctMonoCount) 0) +
    (π.axTerms.foldl (fun s t => s + t.mult.distinctMonoCount) 0)

/-- Total proof size of a `PolySoSRefutation P`. -/
def PolySoSRefutation.size {n : Nat} {P : PolySystem n} (π : PolySoSRefutation P) : Nat :=
  π.sqTerms.length + π.axTerms.length + π.termCount

/-- `monomialSize ≤ termCount` for `PolySoSRefutation`. -/
theorem PolySoSRefutation.monomialSize_le_termCount {n : Nat} {P : PolySystem n}
    (π : PolySoSRefutation P) : π.monomialSize ≤ π.termCount := by
  dsimp only [PolySoSRefutation.monomialSize, PolySoSRefutation.termCount]
  exact Nat.add_le_add
    (foldl_add_le_of_le π.sqTerms (fun t => t.poly.distinctMonoCount) (fun t => t.poly.terms.length)
      (fun t _ => t.poly.distinctMonoCount_le_length))
    (foldl_add_le_of_le π.axTerms (fun t => t.mult.distinctMonoCount) (fun t => t.mult.terms.length)
      (fun t _ => t.mult.distinctMonoCount_le_length))

/-- `monomialSize ≤ size` for `PolySoSRefutation`. -/
theorem PolySoSRefutation.monomialSize_le_size {n : Nat} {P : PolySystem n}
    (π : PolySoSRefutation P) : π.monomialSize ≤ π.size := by
  have h1 := π.monomialSize_le_termCount
  dsimp only [PolySoSRefutation.size]
  omega

/-- Soundness of `PolySoSRefutation`: a refutable `PolySystem n` has no `{0, 1}` integer solution. -/
theorem PolySoSRefutation.sound {n : Nat} {P : PolySystem n} (π : PolySoSRefutation P)
    (a : Assignment n) : ¬ IntSol P a := by
  intro hsol
  have hval := QMLPoly.evalQ_eq_of_equiv π.refutes a
  rw [polySoSCombPoly, QMLPoly.evalQ_add, QMLPoly.evalQ_const] at hval
  have hsq : 0 ≤ (sqTermsPoly π.sqTerms).evalQ a := by
    dsimp only [sqTermsPoly]
    induction π.sqTerms with
    | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
    | cons t rest ih =>
        simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
        exact add_nonneg (mul_nonneg t.coeff_nonneg (mul_self_nonneg _)) ih
  have hax : 0 ≤ (π.axTerms.foldr
      (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
      (QMLPoly.zero n)).evalQ a := by
    have hgen : ∀ ts : List (PolySoSAxiomTerm n), (∀ t ∈ ts, t.ineq ∈ P) →
        0 ≤ (ts.foldr
          (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
          (QMLPoly.zero n)).evalQ a := by
      intro ts hts
      induction ts with
      | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
      | cons t rest ih =>
          simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
          have hineq : 0 ≤ (cpLineqToQMLPoly t.ineq).evalQ a :=
            (cpLineqToQMLPoly_evalQ_nonneg_iff t.ineq a).mpr (hsol t.ineq (hts t List.mem_cons_self))
          exact add_nonneg
            (mul_nonneg t.coeff_nonneg (mul_nonneg (mul_self_nonneg _) hineq))
            (ih fun y hy => hts y (List.mem_cons_of_mem _ hy))
    exact hgen π.axTerms π.ineqs_valid
  linarith

/-- Degree-`D` Sum-of-Squares pseudo-expectation for the Knapsack equation `∑ x_i = b`. -/
structure KnapsackSoSPseudoExp (n D : Nat) (b : ℚ) where
  -- Moment table on multilinear monomials.
  mono : Monomial n → ℚ
  -- Normalization `E[1] = 1`.
  norm_one : evalLinearQ mono (QMLPoly.one n) = 1
  -- Positive semidefiniteness `E[q^2] ≥ 0` for all `q` with `2 * q.maxDeg ≤ D`.
  sq_nonneg : ∀ q : QMLPoly n, 2 * q.maxDeg ≤ D → 0 ≤ evalLinearQ mono (q.mul q)
  -- Knapsack ideal annihilation `E[r * (∑ x_i - b)] = 0` for all `r` with `r.maxDeg + 1 ≤ D`.
  ideal_zero : ∀ r : QMLPoly n, r.maxDeg + 1 ≤ D →
    evalLinearQ mono (r.mul (knapsackPoly n b)) = 0

/-- Evaluate a `KnapsackSoSPseudoExp` on `p : QMLPoly n`. -/
def KnapsackSoSPseudoExp.eval {n D : Nat} {b : ℚ} (E : KnapsackSoSPseudoExp n D b)
    (p : QMLPoly n) : ℚ :=
  evalLinearQ E.mono p

/-- `E.eval` respects `QMLPoly.Equiv`. -/
theorem KnapsackSoSPseudoExp.eval_eq_of_equiv {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) {p q : QMLPoly n} (h : p.Equiv q) :
    E.eval p = E.eval q :=
  evalLinearQ_eq_of_equiv E.mono h

/-- `E.mono (Monomial.one n) = 1`. -/
theorem KnapsackSoSPseudoExp.mono_one {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) : E.mono (Monomial.one n) = 1 := by
  simpa [evalLinearQ_one] using E.norm_one

/-- **Weak Semidefinite Duality for Knapsack `SoS` (`knapsackSoS_blocked_by_pseudoExp`):**
a degree-`D` `KnapsackSoSPseudoExp n D b` rules out every `KnapsackSoSRefutation n b` of
degree at most `D`. -/
theorem knapsackSoS_blocked_by_pseudoExp {n D : Nat} {b : ℚ}
    (E : KnapsackSoSPseudoExp n D b) (π : KnapsackSoSRefutation n b) (hdeg : π.degree ≤ D) :
    False := by
  have hval : E.eval ((sqTermsPoly π.sqTerms).add (π.idealMult.mul (knapsackPoly n b))) = -1 := by
    rw [E.eval_eq_of_equiv π.refutes]
    simp [KnapsackSoSPseudoExp.eval, E.mono_one]
  have hsqDeg : ∀ t ∈ π.sqTerms, 2 * t.poly.maxDeg ≤ D :=
    (sqTermsDegree_le_iff π.sqTerms D).mp (le_trans (le_max_left _ _) hdeg)
  have hsq : 0 ≤ E.eval (sqTermsPoly π.sqTerms) := by
    dsimp only [sqTermsPoly]
    have hgen : ∀ ts : List (SoSSquareTerm n), (∀ t ∈ ts, 2 * t.poly.maxDeg ≤ D) →
        0 ≤ E.eval (ts.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
          (QMLPoly.zero n)) := by
      intro ts hts
      induction ts with
      | nil => simp [KnapsackSoSPseudoExp.eval, evalLinearQ, QMLPoly.zero, ratSum]
      | cons t rest ih =>
          simp only [List.foldr_cons, KnapsackSoSPseudoExp.eval, evalLinearQ_add, evalLinearQ_scale]
          exact add_nonneg
            (mul_nonneg t.coeff_nonneg (E.sq_nonneg t.poly (hts t List.mem_cons_self)))
            (ih fun y hy => hts y (List.mem_cons_of_mem _ hy))
    exact hgen π.sqTerms hsqDeg
  have hid : E.eval (π.idealMult.mul (knapsackPoly n b)) = 0 := by
    by_cases hnil : π.idealMult.terms = []
    · have hz : (π.idealMult.mul (knapsackPoly n b)).Equiv (QMLPoly.zero n) := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        rw [QMLPoly.evalQ_mul]
        have h0 : π.idealMult.evalQ a = 0 := by simp [QMLPoly.evalQ, hnil, ratSum]
        rw [h0, zero_mul]
        simp [QMLPoly.evalQ, QMLPoly.zero, ratSum]
      rw [E.eval_eq_of_equiv hz]
      simp [KnapsackSoSPseudoExp.eval, evalLinearQ, QMLPoly.zero, ratSum]
    · have hmd : π.idealMult.maxDeg + 1 ≤ D := by
        have h2 := le_trans (le_max_right _ _) hdeg
        simpa [KnapsackSoSRefutation.degree, hnil] using h2
      exact E.ideal_zero π.idealMult hmd
  simp only [KnapsackSoSPseudoExp.eval, evalLinearQ_add] at hval
  change E.eval (sqTermsPoly π.sqTerms) + E.eval (π.idealMult.mul (knapsackPoly n b)) = -1 at hval
  linarith

/-- Embed any `PolySoSRefutation (knapsackPolySystem n k)` into a `KnapsackSoSRefutation n (k + 1/2)`
without increasing degree. -/
theorem polySoS_knapsack_blocked_by_pseudoExp {n k D : Nat}
    (E : KnapsackSoSPseudoExp n D (knapsackHalfInt k))
    (π : PolySoSRefutation (knapsackPolySystem n k)) (hdeg : π.degree ≤ D) : False := by
  have hval : E.eval (polySoSCombPoly π.sqTerms π.axTerms) = -1 := by
    rw [E.eval_eq_of_equiv π.refutes]
    simp [KnapsackSoSPseudoExp.eval, E.mono_one]
  have hsqDeg : ∀ t ∈ π.sqTerms, 2 * t.poly.maxDeg ≤ D :=
    (sqTermsDegree_le_iff π.sqTerms D).mp (le_trans (le_max_left _ _) hdeg)
  have haxDeg : ∀ t ∈ π.axTerms, 2 * t.mult.maxDeg + 1 ≤ D := by
    have hgen : ∀ (ts : List (PolySoSAxiomTerm n)) (init : Nat),
        ts.foldl (fun d t => max d (2 * t.mult.maxDeg + 1)) init ≤ D →
        ∀ t ∈ ts, 2 * t.mult.maxDeg + 1 ≤ D := by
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
    exact hgen π.axTerms 0 (le_trans (le_max_right _ _) hdeg)
  have hsq : 0 ≤ E.eval (sqTermsPoly π.sqTerms) := by
    dsimp only [sqTermsPoly]
    have hgen : ∀ ts : List (SoSSquareTerm n), (∀ t ∈ ts, 2 * t.poly.maxDeg ≤ D) →
        0 ≤ E.eval (ts.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
          (QMLPoly.zero n)) := by
      intro ts hts
      induction ts with
      | nil => simp [KnapsackSoSPseudoExp.eval, evalLinearQ, QMLPoly.zero, ratSum]
      | cons t rest ih =>
          simp only [List.foldr_cons, KnapsackSoSPseudoExp.eval, evalLinearQ_add, evalLinearQ_scale]
          exact add_nonneg
            (mul_nonneg t.coeff_nonneg (E.sq_nonneg t.poly (hts t List.mem_cons_self)))
            (ih fun y hy => hts y (List.mem_cons_of_mem _ hy))
    exact hgen π.sqTerms hsqDeg
  have hax : E.eval (π.axTerms.foldr
      (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
      (QMLPoly.zero n)) = 0 := by
    have hgen : ∀ ts : List (PolySoSAxiomTerm n),
        (∀ t ∈ ts, t.ineq ∈ knapsackPolySystem n k) →
        (∀ t ∈ ts, 2 * t.mult.maxDeg + 1 ≤ D) →
        E.eval (ts.foldr
          (fun t acc => (((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)).scale t.coeff).add acc)
          (QMLPoly.zero n)) = 0 := by
      intro ts hmem hts
      induction ts with
      | nil => simp [KnapsackSoSPseudoExp.eval, evalLinearQ, QMLPoly.zero, ratSum]
      | cons t rest ih =>
          simp only [List.foldr_cons, KnapsackSoSPseudoExp.eval, evalLinearQ_add, evalLinearQ_scale]
          have htail := ih (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
            (fun y hy => hts y (List.mem_cons_of_mem _ hy))
          change E.eval _ = 0 at htail
          have ht_deg : (t.mult.mul t.mult).maxDeg + 1 ≤ D := by
            have hm := QMLPoly.maxDeg_mul_le t.mult t.mult
            have hd := hts t List.mem_cons_self
            omega
          have ht_mem := hmem t List.mem_cons_self
          dsimp only [knapsackPolySystem] at ht_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem
          have hterm0 : evalLinearQ E.mono ((t.mult.mul t.mult).mul (cpLineqToQMLPoly t.ineq)) = 0 := by
            rcases ht_mem with heq | heq
            · rw [heq]
              have hev : ((t.mult.mul t.mult).mul (cpLineqToQMLPoly (knapsackLowerIneq n k))).Equiv
                  (((t.mult.mul t.mult).mul (knapsackPoly n (knapsackHalfInt k))).scale 2) :=
                (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _)
                  (cpLineqToQMLPoly_knapsackLower_equiv n k)).trans
                    (QMLPoly.mul_scale_equiv 2 _ _)
              rw [evalLinearQ_eq_of_equiv E.mono hev, evalLinearQ_scale, E.ideal_zero _ ht_deg,
                mul_zero]
            · rw [heq]
              have hev : ((t.mult.mul t.mult).mul (cpLineqToQMLPoly (knapsackUpperIneq n k))).Equiv
                  (((t.mult.mul t.mult).mul (knapsackPoly n (knapsackHalfInt k))).scale (-2)) :=
                (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _)
                  (cpLineqToQMLPoly_knapsackUpper_equiv n k)).trans
                    (QMLPoly.mul_scale_equiv (-2) _ _)
              rw [evalLinearQ_eq_of_equiv E.mono hev, evalLinearQ_scale, E.ideal_zero _ ht_deg,
                mul_zero]
          rw [hterm0, mul_zero, zero_add]
          exact htail
    exact hgen π.axTerms π.ineqs_valid haxDeg
  rw [polySoSCombPoly] at hval
  simp only [KnapsackSoSPseudoExp.eval, evalLinearQ_add] at hval
  change E.eval (sqTermsPoly π.sqTerms) + E.eval _ = -1 at hval
  linarith

/-- Rational Cauchy–Schwarz inequality for `KnapsackSoSPseudoExp`. -/
theorem knapsackPseudo_cauchy_schwarz {n D : Nat} {b : ℚ} (E : KnapsackSoSPseudoExp n D b)
    (p q : QMLPoly n) (hp : 2 * p.maxDeg ≤ D) (hq : 2 * q.maxDeg ≤ D) :
    E.eval (p.mul q) * E.eval (p.mul q) ≤ E.eval (p.mul p) * E.eval (q.mul q) := by
  let A := E.eval (p.mul p)
  let B := E.eval (p.mul q)
  let C := E.eval (q.mul q)
  have hA : 0 ≤ A := E.sq_nonneg p hp
  have hC : 0 ≤ C := E.sq_nonneg q hq
  have hquad : ∀ t : ℚ, 0 ≤ A * t * t + 2 * B * t + C := by
    intro t
    let r := (p.scale t).add q
    have hrdeg : 2 * r.maxDeg ≤ D := by
      dsimp only [r]
      have h1 := QMLPoly.maxDeg_add_le (p.scale t) q
      have h2 := QMLPoly.maxDeg_scale_le t p
      omega
    have hnn := E.sq_nonneg r hrdeg
    have hexp : (r.mul r).Equiv
        ((((p.mul p).scale (t * t)).add ((p.mul q).scale (2 * t))).add (q.mul q)) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      dsimp only [r]
      simp only [QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_scale]
      ring
    have heval := E.eval_eq_of_equiv hexp
    change 0 ≤ E.eval (r.mul r) at hnn
    rw [heval] at hnn
    simp only [KnapsackSoSPseudoExp.eval, evalLinearQ_add, evalLinearQ_scale] at hnn
    change 0 ≤ t * t * A + 2 * t * B + C at hnn
    linarith
  change B * B ≤ A * C
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul]
    by_cases hB0 : B = 0
    · rw [hB0, mul_zero]
    · exfalso
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [hA0] at h1
      have h2B : (2 : ℚ) * B ≠ 0 := by intro h; apply hB0; linarith
      have hsimp : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := mul_div_cancel₀ _ h2B
      linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 := hquad (-B / A)
    have hmul : A * (A * (-B / A) * (-B / A) + 2 * B * (-B / A) + C) = A * C - B * B := by
      field_simp [hA0]
      ring
    have hnn : 0 ≤ A * C - B * B := by
      rw [← hmul]
      exact mul_nonneg hA h1
    linarith

end PNP.KnapsackSymmetricPseudoExpCore
