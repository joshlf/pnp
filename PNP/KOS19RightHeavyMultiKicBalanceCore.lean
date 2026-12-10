/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KOS19EdgeFrontierBase
import PNP.KOS19EdgeFrontierQuotientCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right-Heavy Multi-`k`-ic Balanced DAG Compilation (`KOS '19` §4–§5, Theorem 5.1)

This module formalizes the `Theorem 5.1` balanced degree-halving compilation of arbitrary-fan-in
syntactically multi-`k`-ic arithmetic DAGs (`UnboundedDAG F n`) into poly-size balanced
sum-of-≤5-products circuits (`BalancedSumProdDAG F n`), strictly enforcing `[KOS19-E1]`,
`[KOS19-E2]`, `[KOS19-E5]`, and `[KOS19-E6]`:

1. **Direct Constant-Fan-In Expansion at `|Var| ≤ 2` (`Section 1`, `expandLe2`, `[KOS19-E5]`):**
   - For any polynomial `P` bounded by `Var` vector `v` with `|v| ≤ 2`, `expandLe2 P v` directly
     expands `P` into at most `4` monomial terms of degree `≤ |v| ≤ 2` (and degree `≤ 1` when
     `|v| ≤ 1`), bypassing `(4.2)`/`(4.3)` where `m = 1` fails.
2. **`BalancedSumProdDAG F n` & `ArithDAG` Lowering (`Section 2`):**
   - Models balanced DAGs whose product factors are either earlier balanced gates (`.inl h`) or
     direct input variables (`.inr j`), ensuring gate count and fan-in bounds depend solely on
     `C.wireSize` with zero `n` dependence even when `C.wireSize ≪ n`.
   - Proves polynomial soundness, syntactic `Var` bounds, `IsMultiKic k`, and topological binary
     lowering `balancedSumProdToArithDAG` in `O(numGates * sumFaninBound)` binary gates.
3. **Repaired Balanced Compilation `Theorem 5.1` (`Section 3`, `kos19BalanceDAG`, `[KOS19-E1, E2, E5, E6]`):**
   - Binarizes `C : UnboundedDAG F n` (`binarizeUnboundedDAG`), orients `×` gates right-heavy
     (`orientRightHeavy`), and constructs `[u]` (`valIdx`) and `[u : v]` (`quotIdx`) gates.
   - At `|Var| ≥ 3`, sets `m = ⌈|Var|/2⌉` (`m ≥ 2`), keeps `[w_L]` unexpanded whenever
     `|Var(w_L)| ≤ |Var|/2`, expands via `expandLe2` if `|Var(w_L)| ≤ 2`, and expands via `(4.2)`
     with `m_w = ⌈|Var(w_L)|/2⌉` otherwise (`[KOS19-E1]`), achieving ≤5-factor products where every
     factor satisfies `|Var(h)| ≤ |Var(g)| / 2` and `rank h < rank g`.
4. **`[KOS19-E1]` Kernel-Checked Witness (`Section 4`):**
   - Exhibits concrete quotient circuits distinguishing the unexpanded (`|Var(w_L)| ≤ t/2`) and
     `(4.2)`-expanded (`|Var(w_L)| > t/2`) branches of `expandLeftChild`.
-/

set_option autoImplicit false

namespace PNP.KOS19RightHeavyMultiKicBalanceCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.KOS19EdgeFrontierBase
open PNP.KOS19EdgeFrontierQuotientCore

/-! ## Section 1: Exact Constant-Fan-In Expansion at `|Var| ≤ 2` (`[KOS19-E5]`) -/

/-- Variable occurrence vector `fun i => xs.count i` of a finite variable list `xs`. -/
def listVarVec {n : Nat} (xs : List (Fin n)) : Fin n → Nat :=
  fun i => xs.count i

/-- Convert a finite list of variable indices into its `Fin n →₀ Nat` monomial exponent vector. -/
noncomputable def listMonoToFinsupp {n : Nat} (xs : List (Fin n)) : Fin n →₀ Nat :=
  xs.foldr (fun i μ => μ + Finsupp.single i 1) 0

/-- Coordinatewise value of `listMonoToFinsupp xs` equals `xs.count i`. -/
theorem listMonoToFinsupp_apply {n : Nat} (xs : List (Fin n)) (i : Fin n) :
    listMonoToFinsupp xs i = xs.count i := by
  induction xs with
  | nil => simp [listMonoToFinsupp]
  | cons a tl ih =>
      simp only [listMonoToFinsupp, List.foldr_cons, Finsupp.add_apply]
      change listMonoToFinsupp tl i + Finsupp.single a 1 i = (a :: tl).count i
      rw [ih, Finsupp.single_apply, List.count_cons]
      by_cases hai : a = i <;> simp [hai]

/-- Product of `MvPolynomial.X` over `xs` equals `MvPolynomial.monomial (listMonoToFinsupp xs) 1`. -/
theorem listMono_prod_eq_monomial {F : Type} [CommSemiring F] {n : Nat} (xs : List (Fin n)) :
    ((xs.map MvPolynomial.X).prod : MvPolynomial (Fin n) F) =
      MvPolynomial.monomial (listMonoToFinsupp xs) (1 : F) := by
  induction xs with
  | nil => simp [listMonoToFinsupp, MvPolynomial.monomial_zero']
  | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, ih, listMonoToFinsupp, List.foldr_cons]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]

private theorem list_nodup_map_sum {α : Type} [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) (f : α → Nat) :
    (xs.map f).sum = ∑ i ∈ xs.toFinset, f i := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

private theorem length_flatMap_replicate {α : Type} (xs : List α) (f : α → Nat) :
    (xs.flatMap fun i => List.replicate (f i) i).length = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih => simp [List.flatMap_cons, List.length_replicate, ih]

private theorem count_flatMap_replicate {α : Type} [DecidableEq α] (f : α → Nat) (a : α) :
    ∀ (xs : List α), xs.Nodup →
      (xs.flatMap fun i => List.replicate (f i) i).count a = if a ∈ xs then f a else 0
  | [], _ => by simp
  | x :: tl, hnd => by
      simp only [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.count_append, List.count_replicate, beq_iff_eq]
      rw [count_flatMap_replicate f a tl hnd.2]
      by_cases hax : a = x
      · subst hax
        have hnot : a ∉ tl := hnd.1
        simp [hnot]
      · have hxa : x ≠ a := Ne.symm hax
        simp [hax, hxa]

/-- Flatten a syntactic variable vector `v : Fin n → Nat` into its canonical list of
variable occurrences of length `varCard v`. -/
def varSupportList {n : Nat} (v : Fin n → Nat) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (v i) i

/-- Length of `varSupportList v` equals `varCard v`. -/
theorem varSupportList_length {n : Nat} (v : Fin n → Nat) :
    (varSupportList v).length = varCard v := by
  unfold varSupportList varCard
  rw [length_flatMap_replicate, list_nodup_map_sum (List.finRange n) (List.nodup_finRange n) v,
      List.toFinset_finRange]

/-- Occurrence count of `i` in `varSupportList v` equals `v i`. -/
theorem varSupportList_count {n : Nat} (v : Fin n → Nat) (i : Fin n) :
    (varSupportList v).count i = v i := by
  unfold varSupportList
  rw [count_flatMap_replicate v i (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

/-- Constructive candidate monomial exponent lists covering all `μ ≤ v` when `|v| ≤ 2`. -/
def le2CandidateExps {n : Nat} (v : Fin n → Nat) : List (List (Fin n)) :=
  match varSupportList v with
  | [] => [[]]
  | [a] => [[], [a]]
  | [a, b] => if a = b then [[], [a], [a, a]] else [[], [a], [b], [a, b]]
  | _ => []

/-- Direct monomial expansion (`≤ 4` terms) for polynomials bounded by `|Var| ≤ 2` (`[KOS19-E5]`). -/
noncomputable def expandLe2 {F : Type} [CommSemiring F] {n : Nat}
    (P : MvPolynomial (Fin n) F) (v : Fin n → Nat) : List (F × List (Fin n)) :=
  (le2CandidateExps v).map fun e => (P.coeff (listMonoToFinsupp e), e)

private theorem listVarVec_le_of_mem_le2 {n : Nat} (v : Fin n → Nat) (hv : varCard v ≤ 2) :
    ∀ e ∈ le2CandidateExps v, e.length ≤ varCard v ∧ varLe (listVarVec e) v := by
  have hlen : (varSupportList v).length = varCard v := varSupportList_length v
  intro e he
  have hcnt : ∀ i : Fin n, v i = (varSupportList v).count i := fun i => (varSupportList_count v i).symm
  cases hs : varSupportList v with
  | nil =>
      rw [le2CandidateExps, hs] at he
      simp only [List.mem_singleton] at he; subst he
      exact ⟨by simp, fun _ => Nat.zero_le _⟩
  | cons a tl =>
      cases tl with
      | nil =>
          rw [le2CandidateExps, hs] at he
          have hvc : varCard v = 1 := by rw [← hlen, hs]; simp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨by simp [hvc], fun _ => Nat.zero_le _⟩
          · refine ⟨by simp [hvc], fun i => ?_⟩
            rw [hcnt i, hs, listVarVec]
      | cons b tl2 =>
          cases tl2 with
          | nil =>
              rw [le2CandidateExps, hs] at he
              have hvc : varCard v = 2 := by rw [← hlen, hs]; simp
              by_cases hab : a = b
              · subst hab
                simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl
                · exact ⟨by simp [hvc], fun _ => Nat.zero_le _⟩
                · refine ⟨by simp [hvc], fun i => ?_⟩
                  rw [hcnt i, hs, listVarVec]
                  by_cases hia : a = i <;> simp [hia]
                · refine ⟨by simp [hvc], fun i => ?_⟩
                  rw [hcnt i, hs, listVarVec]
              · simp only [hab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl
                · exact ⟨by simp [hvc], fun _ => Nat.zero_le _⟩
                · refine ⟨by simp [hvc], fun i => ?_⟩
                  rw [hcnt i, hs, listVarVec]
                  by_cases hia : a = i
                  · subst hia; simp
                  · simp [hia]
                · refine ⟨by simp [hvc], fun i => ?_⟩
                  rw [hcnt i, hs, listVarVec]
                  by_cases hib : b = i
                  · subst hib; simp
                  · simp [hib]
                · refine ⟨by simp [hvc], fun i => ?_⟩
                  rw [hcnt i, hs, listVarVec]
          | cons c tl3 =>
              rw [hs] at hlen; simp at hlen; omega

private theorem listMono_ne_of_eval {n : Nat} {xs ys : List (Fin n)} (k : Fin n)
    (hne : xs.count k ≠ ys.count k) : listMonoToFinsupp xs ≠ listMonoToFinsupp ys := by
  intro heq
  have hc := congrArg (fun μ : Fin n →₀ Nat => μ k) heq
  simp only [listMonoToFinsupp_apply] at hc
  exact hne hc

private theorem le2CandidateExps_nodup_and_cover {n : Nat} (v : Fin n → Nat) (hv : varCard v ≤ 2) :
    ((le2CandidateExps v).map listMonoToFinsupp).Nodup ∧
      ∀ μ : Fin n →₀ Nat, (∀ i : Fin n, μ i ≤ v i) →
        μ ∈ (le2CandidateExps v).map listMonoToFinsupp := by
  have hlen : (varSupportList v).length = varCard v := varSupportList_length v
  have hcnt : ∀ i : Fin n, v i = (varSupportList v).count i := fun i => (varSupportList_count v i).symm
  cases hs : varSupportList v with
  | nil =>
      rw [le2CandidateExps, hs]
      refine ⟨by simp, fun μ hμ => ?_⟩
      have h0 : μ = 0 := by
        ext i; have h1 := hμ i; rw [hcnt i, hs] at h1; simpa using h1
      subst h0; simp [listMonoToFinsupp]
  | cons a tl =>
      cases tl with
      | nil =>
          rw [le2CandidateExps, hs]
          constructor
          · dsimp only [List.map]
            rw [List.nodup_cons, List.nodup_cons]
            refine ⟨?_, by simp⟩
            intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            exact listMono_ne_of_eval a (by simp) hm
          · intro μ hμ
            have hother : ∀ i, i ≠ a → μ i = 0 := fun i hia => by
              have h1 := hμ i; rw [hcnt i, hs] at h1
              simp [Ne.symm hia] at h1; omega
            have ha : μ a ≤ 1 := by
              have h1 := hμ a; rw [hcnt a, hs] at h1; simpa using h1
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with h0 | h1
            · left; ext i; rw [listMonoToFinsupp_apply]
              by_cases hia : i = a
              · subst hia; simp [h0]
              · simp [hother i hia]
            · right; ext i; rw [listMonoToFinsupp_apply]
              by_cases hia : i = a
              · subst hia; simp [h1]
              · simp [hother i hia, Ne.symm hia]
      | cons b tl2 =>
          cases tl2 with
          | nil =>
              rw [le2CandidateExps, hs]
              by_cases hab : a = b
              · subst hab
                simp only [↓reduceIte]
                dsimp only [List.map]
                constructor
                · rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
                  refine ⟨?_, ?_, by simp⟩
                  · intro hm
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with h | h
                    · exact listMono_ne_of_eval a (by simp) h
                    · exact listMono_ne_of_eval a (by simp) h
                  · intro hm
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    exact listMono_ne_of_eval a (by simp) hm
                · intro μ hμ
                  have hother : ∀ i, i ≠ a → μ i = 0 := fun i hia => by
                    have h1 := hμ i; rw [hcnt i, hs] at h1
                    simp [Ne.symm hia] at h1; omega
                  have ha : μ a ≤ 2 := by
                    have h1 := hμ a; rw [hcnt a, hs] at h1; simpa using h1
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  have hcases : μ a = 0 ∨ μ a = 1 ∨ μ a = 2 := by omega
                  rcases hcases with h0 | h1 | h2
                  · left; ext i; rw [listMonoToFinsupp_apply]
                    by_cases hia : i = a
                    · subst hia; simp [h0]
                    · simp [hother i hia]
                  · right; left; ext i; rw [listMonoToFinsupp_apply]
                    by_cases hia : i = a
                    · subst hia; simp [h1]
                    · simp [hother i hia, Ne.symm hia]
                  · right; right; ext i; rw [listMonoToFinsupp_apply]
                    by_cases hia : i = a
                    · subst hia; simp [h2]
                    · simp [hother i hia, Ne.symm hia]
              · simp only [hab, ↓reduceIte]
                dsimp only [List.map]
                have hba : b ≠ a := Ne.symm hab
                constructor
                · rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
                  refine ⟨?_, ?_, ?_, by simp⟩
                  · intro hm
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with h | h | h
                    · exact listMono_ne_of_eval a (by simp) h
                    · exact listMono_ne_of_eval b (by simp) h
                    · exact listMono_ne_of_eval a (by simp [hba]) h
                  · intro hm
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with h | h
                    · exact listMono_ne_of_eval a (by simp [hba]) h
                    · exact listMono_ne_of_eval b (by simp [hab]) h
                  · intro hm
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    exact listMono_ne_of_eval a (by simp [hba]) hm
                · intro μ hμ
                  have hother : ∀ i, i ≠ a → i ≠ b → μ i = 0 := fun i hia hib => by
                    have h1 := hμ i; rw [hcnt i, hs] at h1
                    simp [Ne.symm hia, Ne.symm hib] at h1; omega
                  have ha : μ a ≤ 1 := by
                    have h1 := hμ a; rw [hcnt a, hs] at h1; simp [hba] at h1; omega
                  have hb : μ b ≤ 1 := by
                    have h1 := hμ b; rw [hcnt b, hs] at h1; simp [hab] at h1; omega
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with ha0 | ha1 <;>
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb0 | hb1
                  · left; ext i; rw [listMonoToFinsupp_apply]
                    by_cases hia : i = a
                    · subst hia; simp [ha0]
                    · by_cases hib : i = b
                      · subst hib; simp [hb0]
                      · simp [hother i hia hib]
                  · right; right; left; ext i; rw [listMonoToFinsupp_apply]
                    by_cases hia : i = a
                    · subst hia; simp [ha0, hba]
                    · by_cases hib : i = b
                      · subst hib; simp [hb1]
                      · simp [hother i hia hib, Ne.symm hib]
                  · right; left; ext i; rw [listMonoToFinsupp_apply]
                    by_cases hia : i = a
                    · subst hia; simp [ha1]
                    · by_cases hib : i = b
                      · subst hib; simp [hb0, hab]
                      · simp [hother i hia hib, Ne.symm hia]
                  · right; right; right; ext i; rw [listMonoToFinsupp_apply]
                    by_cases hia : i = a
                    · subst hia; simp [ha1, hba]
                    · by_cases hib : i = b
                      · subst hib; simp [hb1, hab]
                      · simp [hother i hia hib, Ne.symm hia, Ne.symm hib]
          | cons c tl3 =>
              rw [hs] at hlen; simp at hlen; omega

private theorem list_nodup_map_sum_finset {α R : Type} [DecidableEq α] [AddCommMonoid R]
    (xs : List α) (hnd : xs.Nodup) (f : α → R) :
    (xs.map f).sum = ∑ a ∈ xs.toFinset, f a := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

/-- **Exact Specification of `expandLe2` (`[KOS19-E5]`):** whenever `PolyDegLeVec P v` and
`varCard v ≤ 2`, `expandLe2 P v` has at most `4` terms (`≤ 2` if `|v| ≤ 1`), each monomial has
length `≤ |v| ≤ 2` (`≤ 1` if `|v| ≤ 1`), preserves `varLe _ v`, and sums to `P`. -/
theorem expandLe2_spec {F : Type} [CommSemiring F] {n : Nat}
    (P : MvPolynomial (Fin n) F) (v : Fin n → Nat) (hv : varCard v ≤ 2) (hP : PolyDegLeVec P v) :
    (expandLe2 P v).length ≤ 4 ∧
    (varCard v ≤ 1 → (expandLe2 P v).length ≤ 2) ∧
    (∀ t ∈ expandLe2 P v, t.2.length ≤ varCard v ∧ varLe (listVarVec t.2) v) ∧
    ((expandLe2 P v).map fun t => MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod).sum = P := by
  have hlen_le4 : (expandLe2 P v).length ≤ 4 := by
    unfold expandLe2 le2CandidateExps
    rw [List.length_map]
    cases varSupportList v with
    | nil => simp
    | cons a tl => cases tl with
      | nil => simp
      | cons b tl2 => cases tl2 with
        | nil => by_cases hab : a = b <;> simp [hab]
        | cons _ _ => simp
  have hlen_le1 : varCard v ≤ 1 → (expandLe2 P v).length ≤ 2 := by
    intro hv1
    have hsl := varSupportList_length v
    unfold expandLe2 le2CandidateExps
    rw [List.length_map]
    cases hs : varSupportList v with
    | nil => simp
    | cons a tl => cases tl with
      | nil => simp
      | cons b _ => rw [hs] at hsl; simp at hsl; omega
  refine ⟨hlen_le4, hlen_le1, ?_, ?_⟩
  · intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact listVarVec_le_of_mem_le2 v hv e he
  · classical
    unfold expandLe2
    rw [List.map_map]
    have hcongr : ((le2CandidateExps v).map
        ((fun t : F × List (Fin n) => MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod) ∘
          fun e => (P.coeff (listMonoToFinsupp e), e))).sum =
        (((le2CandidateExps v).map listMonoToFinsupp).map
          fun μ => MvPolynomial.monomial μ (P.coeff μ)).sum := by
      congr 1; rw [List.map_map]
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply, listMono_prod_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [hcongr]
    obtain ⟨hnd, hcov⟩ := le2CandidateExps_nodup_and_cover v hv
    rw [list_nodup_map_sum_finset _ hnd]
    have hsub : P.support ⊆ ((le2CandidateExps v).map listMonoToFinsupp).toFinset := by
      intro μ hμ
      exact List.mem_toFinset.mpr (hcov μ (hP μ hμ))
    rw [← Finset.sum_subset hsub]
    · exact (MvPolynomial.as_sum P).symm
    · intro μ _ hns
      simp [MvPolynomial.notMem_support_iff.mp hns]

/-! ## Section 2: `BalancedSumProdDAG F n` & Zero-`n`-Overhead Binary Compilation -/

/-- Syntactic variable vector of a balanced product factor (`.inl h` or `.inr j`). -/
def factorVarVec {numGates n : Nat} (varsVec : Fin numGates → (Fin n → Nat)) :
    Fin numGates ⊕ Fin n → (Fin n → Nat)
  | .inl h => varsVec h
  | .inr j => varSingle j

/-- **Balanced Sum-of-≤5-Products Arithmetic DAG (`BalancedSumProdDAG F n`):**
every gate `g : Fin numGates` stores a sum of scaled products `(c, fs)` (`fs.length ≤ 5`)
whose factors `fs` are either earlier balanced gates (`.inl h` with `rank h < rank g` and
`|Var(h)| ≤ |Var(g)| / 2` when `2 ≤ |Var(g)|`) or direct input variables (`.inr j`).
Input variables do not occupy slots in `Fin numGates`, keeping `numGates` and `sumFaninBound`
strictly independent of `n`. -/
structure BalancedSumProdDAG (F : Type) (n : Nat) where
  numGates : Nat
  gates : Fin numGates → List (F × List (Fin numGates ⊕ Fin n))
  output : Fin numGates
  varsVec : Fin numGates → (Fin n → Nat)
  rank : Fin numGates → Nat
  sumFaninBound : Nat
  valid : ∀ g : Fin numGates,
    (gates g).length ≤ sumFaninBound ∧
    1 ≤ rank g ∧
    ∀ term ∈ gates g,
      term.2.length ≤ 5 ∧
      varLe (fun i => (term.2.map fun f => factorVarVec varsVec f i).sum) (varsVec g) ∧
      (varCard (varsVec g) ≤ 1 → term.2.length ≤ 1) ∧
      ∀ f ∈ term.2, match f with
        | .inl h =>
            rank h < rank g ∧
            (2 ≤ varCard (varsVec g) → varCard (varsVec h) ≤ varCard (varsVec g) / 2)
        | .inr _ => True

namespace BalancedSumProdDAG

/-- Syntactic variable degree vector of a single balanced factor `.inl h` or `.inr j`. -/
def factorVar {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) :
    Fin B.numGates ⊕ Fin n → (Fin n → Nat) :=
  factorVarVec B.varsVec

/-- Gate rank of a balanced factor (input variables `.inr j` sit at rank `0`). -/
def factorRank {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) :
    Fin B.numGates ⊕ Fin n → Nat
  | .inl h => B.rank h
  | .inr _ => 0

/-- Every factor appearing in any term of gate `g` satisfies `factorRank f < B.rank g` and
variable halving `|Var(f)| ≤ |Var(g)| / 2` when `2 ≤ |Var(g)|`. -/
theorem factor_spec {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) (g : Fin B.numGates)
    {term : F × List (Fin B.numGates ⊕ Fin n)} (ht : term ∈ B.gates g)
    {f : Fin B.numGates ⊕ Fin n} (hf : f ∈ term.2) :
    B.factorRank f < B.rank g ∧
      (2 ≤ varCard (B.varsVec g) → varCard (B.factorVar f) ≤ varCard (B.varsVec g) / 2) := by
  have hvg := B.valid g
  have htf := (hvg.2.2 term ht).2.2.2 f hf
  cases f with
  | inl h => exact htf
  | inr j =>
      refine ⟨by simp [factorRank]; omega, fun hg2 => ?_⟩
      simp only [factorVar, factorVarVec, varCard_single]; omega

/-- Syntactic multi-`k`-icity of a `BalancedSumProdDAG F n`: every gate's `varsVec` has
coordinatewise degree at most `k`. -/
def IsMultiKic {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) (k : Nat) : Prop :=
  ∀ g : Fin B.numGates, IsMultiKicVec k (B.varsVec g)

/-- Recursive polynomial evaluation at gate `g` of `B : BalancedSumProdDAG F n`. -/
noncomputable def evalGate {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (g : Fin B.numGates) : MvPolynomial (Fin n) F :=
  ((B.gates g).map fun term =>
    MvPolynomial.C term.1 *
      (term.2.map fun f =>
        match f with
        | .inl h => if _hlt : B.rank h < B.rank g then B.evalGate h else 0
        | .inr j => MvPolynomial.X j).prod).sum
termination_by B.rank g

/-- Unfolding lemma for `BalancedSumProdDAG.evalGate`. -/
theorem evalGate_eq {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (g : Fin B.numGates) :
    B.evalGate g = ((B.gates g).map fun term =>
      MvPolynomial.C term.1 * (term.2.map fun f =>
        match f with | .inl h => B.evalGate h | .inr j => MvPolynomial.X j).prod).sum := by
  rw [evalGate]
  congr 1
  refine List.map_congr_left fun term ht => ?_
  congr 2
  refine List.map_congr_left fun f hf => ?_
  cases f with
  | inl h =>
      have hlt : B.rank h < B.rank g := ((B.valid g).2.2 term ht).2.2.2 (.inl h) hf |>.1
      simp [hlt]
  | inr j => rfl

/-- Formal output polynomial `B.evalGate B.output` of `B : BalancedSumProdDAG F n`. -/
noncomputable def toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) : MvPolynomial (Fin n) F :=
  B.evalGate B.output

/-- Evaluate a single balanced factor `.inl h` or `.inr j`. -/
noncomputable def evalFactor {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) : Fin B.numGates ⊕ Fin n → MvPolynomial (Fin n) F
  | .inl h => B.evalGate h
  | .inr j => MvPolynomial.X j

/-- Every gate `g` of `B : BalancedSumProdDAG F n` satisfies `PolyDegLeVec (B.evalGate g) (B.varsVec g)`. -/
theorem evalGate_polyDegLeVec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) :
    ∀ g : Fin B.numGates, PolyDegLeVec (B.evalGate g) (B.varsVec g) := by
  intro g
  suffices h : ∀ r (u : Fin B.numGates), B.rank u ≤ r →
      PolyDegLeVec (B.evalGate u) (B.varsVec u) from
    h (B.rank g) g (Nat.le_refl _)
  intro r
  induction r with
  | zero =>
      intro u hu
      have h1 := (B.valid u).2.1
      omega
  | succ r ih =>
      intro u hu
      rw [B.evalGate_eq]
      have hvu := B.valid u
      refine polyDegLeVec_list_sum _ _ (B.gates u) fun term ht => ?_
      have hterm := hvu.2.2 term ht
      refine polyDegLeVec_smul term.1 (polyDegLeVec_mono hterm.2.1 ?_)
      refine polyDegLeVec_list_prod
        (fun f => match f with | .inl h => B.evalGate h | .inr j => MvPolynomial.X j)
        (factorVarVec B.varsVec)
        term.2 fun f hf => ?_
      cases f with
      | inl h =>
          have hr_lt := (hterm.2.2.2 (.inl h) hf).1
          exact ih h (by omega)
      | inr j => exact polyDegLeVec_X j

private def rankInsert {F : Type} {n : Nat} (B : BalancedSumProdDAG F n)
    (g : Fin B.numGates) : List (Fin B.numGates) → List (Fin B.numGates)
  | [] => [g]
  | x :: xs => if B.rank g ≤ B.rank x then g :: x :: xs else x :: rankInsert B g xs

private def rankSort {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) :
    List (Fin B.numGates) → List (Fin B.numGates)
  | [] => []
  | g :: gs => rankInsert B g (rankSort B gs)

private theorem mem_rankInsert {F : Type} {n : Nat} (B : BalancedSumProdDAG F n)
    (g : Fin B.numGates) : ∀ (xs : List (Fin B.numGates)) (y : Fin B.numGates),
      y ∈ rankInsert B g xs ↔ y = g ∨ y ∈ xs
  | [], y => by simp [rankInsert]
  | x :: xs, y => by
      simp only [rankInsert]
      split_ifs
      · simp [List.mem_cons]
      · simp [List.mem_cons, mem_rankInsert B g xs y, or_left_comm]

private theorem mem_rankSort {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) :
    ∀ (xs : List (Fin B.numGates)) (y : Fin B.numGates), y ∈ rankSort B xs ↔ y ∈ xs
  | [], y => by simp [rankSort]
  | g :: gs, y => by
      simp only [rankSort, mem_rankInsert, mem_rankSort B gs, List.mem_cons]

private theorem rankSort_length {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) :
    ∀ xs : List (Fin B.numGates), (rankSort B xs).length = xs.length := by
  have hlen : ∀ (g : Fin B.numGates) (xs : List (Fin B.numGates)),
      (rankInsert B g xs).length = xs.length + 1 := fun g xs => by
    induction xs with
    | nil => simp [rankInsert]
    | cons x tl ih =>
        simp only [rankInsert]; split_ifs <;> simp [ih]
  intro xs; induction xs with
  | nil => simp [rankSort]
  | cons x tl ih => simp [rankSort, hlen, ih]

private theorem nodup_rankSort {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) :
    ∀ xs : List (Fin B.numGates), xs.Nodup → (rankSort B xs).Nodup := by
  have hins : ∀ (g : Fin B.numGates) (xs : List (Fin B.numGates)),
      g ∉ xs → xs.Nodup → (rankInsert B g xs).Nodup := fun g xs hg hnd => by
    induction xs with
    | nil => simp [rankInsert]
    | cons x tl ih =>
        simp only [rankInsert]
        simp only [List.mem_cons, not_or, List.nodup_cons] at hg hnd
        split_ifs
        · simp [List.nodup_cons, hg.1, hg.2, hnd.1, hnd.2]
        · refine List.nodup_cons.mpr ⟨?_, ih hg.2 hnd.2⟩
          intro hm; rw [mem_rankInsert] at hm
          rcases hm with rfl | hx
          · exact hg.1 rfl
          · exact hnd.1 hx
  intro xs hnd; induction xs with
  | nil => simp [rankSort]
  | cons x tl ih =>
      simp only [List.nodup_cons] at hnd
      exact hins x _ (by simpa [mem_rankSort] using hnd.1) (ih hnd.2)

private theorem pairwise_rankSort {F : Type} {n : Nat} (B : BalancedSumProdDAG F n) :
    ∀ xs : List (Fin B.numGates), (rankSort B xs).Pairwise fun a b => B.rank a ≤ B.rank b := by
  have hins : ∀ (g : Fin B.numGates) (xs : List (Fin B.numGates)),
      (xs.Pairwise fun a b => B.rank a ≤ B.rank b) →
      (rankInsert B g xs).Pairwise fun a b => B.rank a ≤ B.rank b := fun g xs hpw => by
    induction xs with
    | nil => simp [rankInsert]
    | cons x tl ih =>
        simp only [rankInsert]
        simp only [List.pairwise_cons] at hpw
        split_ifs with hle
        · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr hpw⟩
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hle
          · exact hle.trans (hpw.1 y hy)
        · refine List.pairwise_cons.mpr ⟨?_, ih hpw.2⟩
          intro y hy
          rw [mem_rankInsert] at hy
          rcases hy with rfl | hy
          · omega
          · exact hpw.1 y hy
  intro xs; induction xs with
  | nil => simp [rankSort]
  | cons x tl ih => exact hins x _ (ih)

private def emitFactorList {F : Type} {n numGates : Nat} (idxMap : Fin numGates → Nat)
    (gs : List (ArithGate F n)) (acc : Nat) : List (Fin numGates ⊕ Fin n) → List (ArithGate F n) × Nat
  | [] => (gs, acc)
  | f :: fs =>
      match f with
      | .inl h =>
          let next := gs.length
          emitFactorList idxMap (gs ++ [.mul acc (idxMap h)]) next fs
      | .inr j =>
          let vIdx := gs.length
          let mIdx := gs.length + 1
          emitFactorList idxMap (gs ++ [.var j, .mul acc vIdx]) mIdx fs

private def emitTermsList {F : Type} [Zero F] {n numGates : Nat} (idxMap : Fin numGates → Nat)
    (gs : List (ArithGate F n)) (acc : Nat) :
    List (F × List (Fin numGates ⊕ Fin n)) → List (ArithGate F n) × Nat
  | [] => (gs, acc)
  | t :: ts =>
      let cIdx := gs.length
      let (gs1, tIdx) := emitFactorList idxMap (gs ++ [.const t.1]) cIdx t.2
      let sIdx := gs1.length
      emitTermsList idxMap (gs1 ++ [.add acc tIdx]) sIdx ts

private def compileBalancedLoop {F : Type} [Zero F] {n : Nat} (B : BalancedSumProdDAG F n)
    (idxMap : Fin B.numGates → Nat) (gs : List (ArithGate F n)) :
    List (Fin B.numGates) → List (ArithGate F n) × (Fin B.numGates → Nat)
  | [] => (gs, idxMap)
  | g :: rest =>
      let zIdx := gs.length
      let (gs', out) := emitTermsList idxMap (gs ++ [.const 0]) zIdx (B.gates g)
      let idxMap' := fun x => if x = g then out else idxMap x
      compileBalancedLoop B idxMap' gs' rest

/-- Compile any `BalancedSumProdDAG F n` into an equivalent binary `ArithDAG F n` in
`O(numGates * sumFaninBound)` binary gates with zero `n` dependence. -/
def balancedSumProdToArithDAG {F : Type} [Zero F] {n : Nat}
    (B : BalancedSumProdDAG F n) : ArithDAG F n :=
  let order := rankSort B (List.finRange B.numGates)
  let (gs, idxMap) := compileBalancedLoop B (fun _ => 0) [] order
  ⟨gs, idxMap B.output⟩

private theorem gatesValidFrom_snoc_here {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n)
    (hval : ArithDAG.gatesValidFrom 0 gs = true) (hg : g.valid gs.length = true) :
    ArithDAG.gatesValidFrom 0 (gs ++ [g]) = true := by
  have hrec : ∀ (base : Nat) (xs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom base xs = true → g.valid (base + xs.length) = true →
      ArithDAG.gatesValidFrom base (xs ++ [g]) = true := by
    intro base xs hxs hgx
    induction xs generalizing base with
    | nil => simp [ArithDAG.gatesValidFrom] at hgx ⊢; exact hgx
    | cons x tl ih =>
        simp only [List.cons_append, ArithDAG.gatesValidFrom, Bool.and_eq_true] at hxs ⊢
        refine ⟨hxs.1, ih (base + 1) hxs.2 ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm] using hgx
  exact hrec 0 gs hval (by simpa using hg)

private theorem evalWires_append_prefix {F : Type} [CommSemiring F] {n : Nat}
    (gs ext : List (ArithGate F n)) {i : Nat} (hi : i < gs.length) :
    (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
        (gs ++ ext)).getD i 0 =
      (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD i 0 := by
  unfold ArithDAG.evalWires
  rw [List.foldl_append]
  have hlen : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
      MvPolynomial.C MvPolynomial.X gs).length = gs.length := ArithDAG.evalWires_length _ _ gs
  unfold ArithDAG.evalWires at hlen
  exact foldl_snoc_getD_prefix_gen
    (ArithGate.evalStep (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X) 0 ext _
    (by omega)

private theorem evalWires_snoc_getD_self {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n) :
    (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
        (gs ++ [g])).getD gs.length 0 =
      g.evalStep MvPolynomial.C MvPolynomial.X
        (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs) := by
  unfold ArithDAG.evalWires
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
      MvPolynomial.C MvPolynomial.X gs).length = gs.length := ArithDAG.evalWires_length _ _ gs
  unfold ArithDAG.evalWires at hlen
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

private theorem arithDAGVarWires_snoc_getD_self {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n) :
    (arithDAGVarWires (gs ++ [g])).getD gs.length (fun _ => 0) =
      arithGateVarStep (arithDAGVarWires gs) g := by
  unfold arithDAGVarWires
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen := arithDAGVarWires_length gs
  unfold arithDAGVarWires at hlen
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

private theorem emitFactorList_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (idxMap : Fin B.numGates → Nat) (k : Nat)
    (targetVar : Fin n → Nat) (hk_target : IsMultiKicVec k targetVar) :
    ∀ (fs : List (Fin B.numGates ⊕ Fin n)) (gs : List (ArithGate F n))
      (acc : Nat) (accVal : MvPolynomial (Fin n) F) (accBound : Fin n → Nat),
      ArithDAG.gatesValidFrom 0 gs = true →
      acc < gs.length →
      (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
        acc 0 = accVal →
      varLe ((arithDAGVarWires gs).getD acc (fun _ => 0)) accBound →
      varLe (varAdd accBound (fun i => (fs.map fun f => B.factorVar f i).sum)) targetVar →
      (∀ j < gs.length, IsMultiKicVec k ((arithDAGVarWires gs).getD j (fun _ => 0))) →
      (∀ f ∈ fs, match f with
        | .inl h =>
            idxMap h < gs.length ∧
            (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
              (idxMap h) 0 = B.evalGate h ∧
            varLe ((arithDAGVarWires gs).getD (idxMap h) (fun _ => 0)) (B.varsVec h)
        | .inr _ => True) →
      let res := emitFactorList idxMap gs acc fs
      (∃ ext, res.1 = gs ++ ext) ∧
      res.1.length ≤ gs.length + 2 * fs.length ∧
      ArithDAG.gatesValidFrom 0 res.1 = true ∧
      res.2 < res.1.length ∧
      (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X res.1).getD
        res.2 0 = accVal * (fs.map B.evalFactor).prod ∧
      varLe ((arithDAGVarWires res.1).getD res.2 (fun _ => 0)) targetVar ∧
      (∀ j < res.1.length, IsMultiKicVec k ((arithDAGVarWires res.1).getD j (fun _ => 0)))
  | [], gs, acc, accVal, accBound, hval, hacc_lt, hacc_ev, hacc_var, hbound, hmk_gs, _ => by
      dsimp only [emitFactorList]
      refine ⟨⟨[], by simp⟩, by simp, hval, hacc_lt, ?_, ?_, hmk_gs⟩
      · simpa using hacc_ev
      · intro i
        have h1 := hacc_var i
        have h2 := hbound i
        dsimp only [varAdd, List.map_nil, List.sum_nil] at h2
        omega
  | f :: fs, gs, acc, accVal, accBound, hval, hacc_lt, hacc_ev, hacc_var, hbound, hmk_gs, hfs => by
      have hf_spec := hfs f List.mem_cons_self
      cases f with
      | inl h =>
          rcases hf_spec with ⟨hh_lt, hh_ev, hh_var⟩
          let g1 : ArithGate F n := .mul acc (idxMap h)
          let gs1 := gs ++ [g1]
          have hg1_val : g1.valid gs.length = true := by
            simp only [g1, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hacc_lt, hh_lt⟩
          have hval1 : ArithDAG.gatesValidFrom 0 gs1 = true :=
            gatesValidFrom_snoc_here gs g1 hval hg1_val
          have hnext_lt : gs.length < gs1.length := by simp [gs1]
          have hnext_ev : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
              MvPolynomial.C MvPolynomial.X gs1).getD gs.length 0 = accVal * B.evalGate h := by
            rw [evalWires_snoc_getD_self, ArithGate.evalStep, hacc_ev, hh_ev]
          let accBound1 : Fin n → Nat := varAdd accBound (B.varsVec h)
          have hnext_var : varLe ((arithDAGVarWires gs1).getD gs.length (fun _ => 0)) accBound1 := by
            intro i
            rw [arithDAGVarWires_snoc_getD_self, arithGateVarStep]
            exact Nat.add_le_add (hacc_var i) (hh_var i)
          have hbound1 : varLe
              (varAdd accBound1 (fun i => (fs.map fun x => B.factorVar x i).sum)) targetVar := by
            intro i
            have hi := hbound i
            simp only [varAdd, List.map_cons, List.sum_cons, factorVar, factorVarVec,
              accBound1] at hi ⊢
            omega
          have hmk1 : ∀ j < gs1.length,
              IsMultiKicVec k ((arithDAGVarWires gs1).getD j (fun _ => 0)) := by
            intro j hj
            simp only [gs1, List.length_append, List.length_singleton] at hj
            by_cases hj_old : j < gs.length
            · rw [arithDAGVarWires_prefix_getD gs [g1] hj_old]
              exact hmk_gs j hj_old
            · have hj_eq : j = gs.length := by omega
              subst hj_eq
              intro i
              have hv1 := hnext_var i
              have hv2 := hbound1 i
              have hk := hk_target i
              dsimp only [accBound1, varAdd] at hv1 hv2
              omega
          have hfs1 : ∀ f' ∈ fs, match f' with
              | .inl h' =>
                  idxMap h' < gs1.length ∧
                  (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
                    MvPolynomial.C MvPolynomial.X gs1).getD (idxMap h') 0 = B.evalGate h' ∧
                  varLe ((arithDAGVarWires gs1).getD (idxMap h') (fun _ => 0)) (B.varsVec h')
              | .inr _ => True := by
            intro f' hf'
            have hspec' := hfs f' (List.mem_cons_of_mem _ hf')
            cases f' with
            | inl h' =>
                rcases hspec' with ⟨hlt', hev', hvar'⟩
                refine ⟨by simp [gs1]; omega, ?_, ?_⟩
                · rw [evalWires_append_prefix gs [g1] hlt', hev']
                · rw [arithDAGVarWires_prefix_getD gs [g1] hlt']; exact hvar'
            | inr _ => trivial
          obtain ⟨⟨ext, hext⟩, hlen, hres_val, hout, hev, hres_var, hres_mk⟩ :=
            emitFactorList_spec B idxMap k targetVar hk_target fs gs1 gs.length
              (accVal * B.evalGate h) accBound1 hval1 hnext_lt hnext_ev hnext_var hbound1 hmk1 hfs1
          have hres_eq : emitFactorList idxMap gs acc (.inl h :: fs) =
              emitFactorList idxMap gs1 gs.length fs := by
            simp only [emitFactorList, gs1, g1]
          have hflen : (Sum.inl h :: fs : List (Fin B.numGates ⊕ Fin n)).length = fs.length + 1 := rfl
          rw [hres_eq]
          refine ⟨⟨g1 :: ext, ?_⟩, ?_, hres_val, hout, ?_, hres_var, hres_mk⟩
          · rw [hext]; simp [gs1, List.append_assoc]
          · have : gs1.length = gs.length + 1 := by simp [gs1]
            omega
          · simpa [evalFactor, List.map_cons, List.prod_cons, mul_assoc] using hev
      | inr x =>
          let gv : ArithGate F n := .var x
          let g1 : ArithGate F n := .mul acc gs.length
          let gs0 := gs ++ [gv]
          let gs1 := gs0 ++ [g1]
          have hgv_val : gv.valid gs.length = true := rfl
          have hval0 : ArithDAG.gatesValidFrom 0 gs0 = true :=
            gatesValidFrom_snoc_here gs gv hval hgv_val
          have hg1_val : g1.valid gs0.length = true := by
            simp only [g1, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq, gs0,
              List.length_append, List.length_singleton]
            exact ⟨by omega, by omega⟩
          have hval1 : ArithDAG.gatesValidFrom 0 gs1 = true :=
            gatesValidFrom_snoc_here gs0 g1 hval0 hg1_val
          have hm_lt : gs.length + 1 < gs1.length := by simp [gs1, gs0]
          have hv_ev : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
              MvPolynomial.C MvPolynomial.X gs0).getD gs.length 0 = MvPolynomial.X x := by
            rw [evalWires_snoc_getD_self]; rfl
          have hm_ev : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
              MvPolynomial.C MvPolynomial.X gs1).getD (gs.length + 1) 0 =
              accVal * MvPolynomial.X x := by
            have hlen0 : gs0.length = gs.length + 1 := by simp [gs0]
            calc (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                  gs1).getD (gs.length + 1) 0
              _ = (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                    (gs0 ++ [g1])).getD gs0.length 0 := by rw [hlen0]
              _ = g1.evalStep MvPolynomial.C MvPolynomial.X
                    (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                      gs0) := evalWires_snoc_getD_self gs0 g1
              _ = (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                    gs0).getD acc 0 *
                  (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                    gs0).getD gs.length 0 := rfl
              _ = accVal * MvPolynomial.X x := by
                    rw [evalWires_append_prefix gs [gv] hacc_lt, hacc_ev, hv_ev]
          let accBound1 : Fin n → Nat := varAdd accBound (varSingle x)
          have hnext_var : varLe ((arithDAGVarWires gs1).getD (gs.length + 1) (fun _ => 0)) accBound1 := by
            intro i
            have hlen0 : gs0.length = gs.length + 1 := by simp [gs0]
            have hvar0 : (arithDAGVarWires gs0).getD gs.length (fun _ => 0) = varSingle x := by
              rw [arithDAGVarWires_snoc_getD_self]; rfl
            have hpre_acc : (arithDAGVarWires gs0).getD acc (fun _ => 0) =
                (arithDAGVarWires gs).getD acc (fun _ => 0) :=
              arithDAGVarWires_prefix_getD gs [gv] hacc_lt
            have hstep : (arithDAGVarWires gs1).getD gs0.length (fun _ => 0) =
                arithGateVarStep (arithDAGVarWires gs0) g1 :=
              arithDAGVarWires_snoc_getD_self gs0 g1
            rw [← hlen0, hstep]
            dsimp only [g1, arithGateVarStep, accBound1, varAdd]
            rw [hpre_acc, hvar0]
            exact Nat.add_le_add (hacc_var i) (Nat.le_refl _)
          have hbound1 : varLe
              (varAdd accBound1 (fun i => (fs.map fun y => B.factorVar y i).sum)) targetVar := by
            intro i
            have hi := hbound i
            simp only [varAdd, List.map_cons, List.sum_cons, factorVar, factorVarVec,
              accBound1] at hi ⊢
            omega
          have hmk1 : ∀ j < gs1.length,
              IsMultiKicVec k ((arithDAGVarWires gs1).getD j (fun _ => 0)) := by
            intro j hj
            simp only [gs1, gs0, List.length_append, List.length_singleton] at hj
            by_cases hj_old : j < gs.length
            · rw [show gs1 = gs ++ [gv, g1] by simp [gs1, gs0],
                  arithDAGVarWires_prefix_getD gs [gv, g1] hj_old]
              exact hmk_gs j hj_old
            · by_cases hj_v : j = gs.length
              · subst hj_v
                rw [arithDAGVarWires_prefix_getD gs0 [g1] (by simp [gs0]),
                    arithDAGVarWires_snoc_getD_self]
                intro i
                have hi := hbound i
                have hk := hk_target i
                simp only [varAdd, List.map_cons, List.sum_cons, factorVar, factorVarVec] at hi
                change varSingle x i ≤ k
                omega
              · have hj_m : j = gs.length + 1 := by omega
                subst hj_m
                intro i
                have hv1 := hnext_var i
                have hv2 := hbound1 i
                have hk := hk_target i
                dsimp only [accBound1, varAdd] at hv1 hv2
                omega
          have hfs1 : ∀ f' ∈ fs, match f' with
              | .inl h' =>
                  idxMap h' < gs1.length ∧
                  (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
                    MvPolynomial.C MvPolynomial.X gs1).getD (idxMap h') 0 = B.evalGate h' ∧
                  varLe ((arithDAGVarWires gs1).getD (idxMap h') (fun _ => 0)) (B.varsVec h')
              | .inr _ => True := by
            intro f' hf'
            have hspec' := hfs f' (List.mem_cons_of_mem _ hf')
            cases f' with
            | inl h' =>
                rcases hspec' with ⟨hlt', hev', hvar'⟩
                refine ⟨by simp [gs1, gs0]; omega, ?_, ?_⟩
                · rw [show gs1 = gs ++ [gv, g1] by simp [gs1, gs0],
                      evalWires_append_prefix gs [gv, g1] hlt', hev']
                · rw [show gs1 = gs ++ [gv, g1] by simp [gs1, gs0],
                      arithDAGVarWires_prefix_getD gs [gv, g1] hlt']
                  exact hvar'
            | inr _ => trivial
          obtain ⟨⟨ext, hext⟩, hlen, hres_val, hout, hev, hres_var, hres_mk⟩ :=
            emitFactorList_spec B idxMap k targetVar hk_target fs gs1 (gs.length + 1)
              (accVal * MvPolynomial.X x) accBound1 hval1 hm_lt hm_ev hnext_var hbound1 hmk1 hfs1
          have hres_eq : emitFactorList idxMap gs acc (.inr x :: fs) =
              emitFactorList idxMap gs1 (gs.length + 1) fs := by
            simp only [emitFactorList, gs1, gs0, gv, g1, List.append_assoc, List.cons_append,
              List.nil_append]
          have hflen : (Sum.inr x :: fs : List (Fin B.numGates ⊕ Fin n)).length = fs.length + 1 := rfl
          rw [hres_eq]
          refine ⟨⟨gv :: g1 :: ext, ?_⟩, ?_, hres_val, hout, ?_, hres_var, hres_mk⟩
          · rw [hext]; simp [gs1, gs0, List.append_assoc]
          · have : gs1.length = gs.length + 2 := by simp [gs1, gs0]
            omega
          · simpa [evalFactor, List.map_cons, List.prod_cons, mul_assoc] using hev

private theorem emitTermsList_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (idxMap : Fin B.numGates → Nat) (k : Nat)
    (targetVar : Fin n → Nat) (hk_target : IsMultiKicVec k targetVar) :
    ∀ (ts : List (F × List (Fin B.numGates ⊕ Fin n))) (gs : List (ArithGate F n))
      (acc : Nat) (accVal : MvPolynomial (Fin n) F),
      ArithDAG.gatesValidFrom 0 gs = true →
      acc < gs.length →
      (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
        acc 0 = accVal →
      varLe ((arithDAGVarWires gs).getD acc (fun _ => 0)) targetVar →
      (∀ j < gs.length, IsMultiKicVec k ((arithDAGVarWires gs).getD j (fun _ => 0))) →
      (∀ t ∈ ts, t.2.length ≤ 5 ∧
        varLe (fun i => (t.2.map fun f => B.factorVar f i).sum) targetVar ∧
        ∀ f ∈ t.2, match f with
          | .inl h =>
              idxMap h < gs.length ∧
              (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
                (idxMap h) 0 = B.evalGate h ∧
              varLe ((arithDAGVarWires gs).getD (idxMap h) (fun _ => 0)) (B.varsVec h)
          | .inr _ => True) →
      let res := emitTermsList idxMap gs acc ts
      (∃ ext, res.1 = gs ++ ext) ∧
      res.1.length ≤ gs.length + 12 * ts.length ∧
      ArithDAG.gatesValidFrom 0 res.1 = true ∧
      res.2 < res.1.length ∧
      (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X res.1).getD
        res.2 0 = accVal + (ts.map fun t => MvPolynomial.C t.1 * (t.2.map B.evalFactor).prod).sum ∧
      varLe ((arithDAGVarWires res.1).getD res.2 (fun _ => 0)) targetVar ∧
      (∀ j < res.1.length, IsMultiKicVec k ((arithDAGVarWires res.1).getD j (fun _ => 0)))
  | [], gs, acc, accVal, hval, hacc_lt, hacc_ev, hacc_var, hmk_gs, _ => by
      refine ⟨⟨[], by simp [emitTermsList]⟩, by simp [emitTermsList], hval, hacc_lt, ?_, ?_, hmk_gs⟩
      · simpa [emitTermsList] using hacc_ev
      · simpa [emitTermsList] using hacc_var
  | t :: ts, gs, acc, accVal, hval, hacc_lt, hacc_ev, hacc_var, hmk_gs, hts => by
      have ht_spec := hts t List.mem_cons_self
      let gc : ArithGate F n := .const t.1
      let gs0 := gs ++ [gc]
      have hval0 : ArithDAG.gatesValidFrom 0 gs0 = true := gatesValidFrom_snoc_here gs gc hval rfl
      have hc_lt : gs.length < gs0.length := by simp [gs0]
      have hc_ev : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
          MvPolynomial.C MvPolynomial.X gs0).getD gs.length 0 = MvPolynomial.C t.1 := by
        rw [evalWires_snoc_getD_self]; rfl
      have hc_var : varLe ((arithDAGVarWires gs0).getD gs.length (fun _ => 0)) (fun _ => 0) := by
        intro i; rw [arithDAGVarWires_snoc_getD_self]; rfl
      have hbound0 : varLe
          (varAdd (fun _ => 0) (fun i => (t.2.map fun f => B.factorVar f i).sum)) targetVar := by
        intro i; simpa [varAdd] using ht_spec.2.1 i
      have hmk0 : ∀ j < gs0.length,
          IsMultiKicVec k ((arithDAGVarWires gs0).getD j (fun _ => 0)) := by
        intro j hj
        simp only [gs0, List.length_append, List.length_singleton] at hj
        by_cases hj_old : j < gs.length
        · rw [arithDAGVarWires_prefix_getD gs [gc] hj_old]; exact hmk_gs j hj_old
        · have hj_eq : j = gs.length := by omega
          subst hj_eq; intro i
          have hv := hc_var i
          dsimp only at hv
          omega
      have hfs0 : ∀ f ∈ t.2, match f with
          | .inl h =>
              idxMap h < gs0.length ∧
              (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs0).getD
                (idxMap h) 0 = B.evalGate h ∧
              varLe ((arithDAGVarWires gs0).getD (idxMap h) (fun _ => 0)) (B.varsVec h)
          | .inr _ => True := by
        intro f hf
        have hf_s := ht_spec.2.2 f hf
        cases f with
        | inl h =>
            rcases hf_s with ⟨hlt', hev', hvar'⟩
            refine ⟨by simp [gs0]; omega, ?_, ?_⟩
            · rw [evalWires_append_prefix gs [gc] hlt', hev']
            · rw [arithDAGVarWires_prefix_getD gs [gc] hlt']; exact hvar'
        | inr _ => trivial
      obtain ⟨⟨ext1, hext1⟩, hlen1, hval1, htIdx_lt, htIdx_ev, htIdx_var, hmk1⟩ :=
        emitFactorList_spec B idxMap k targetVar hk_target t.2 gs0 gs.length (MvPolynomial.C t.1)
          (fun _ => 0) hval0 hc_lt hc_ev hc_var hbound0 hmk0 hfs0
      let gs1 := (emitFactorList idxMap gs0 gs.length t.2).1
      let tIdx := (emitFactorList idxMap gs0 gs.length t.2).2
      let gs2 := gs1 ++ [.add acc tIdx]
      have hext_gs1 : gs1 = gs ++ (gc :: ext1) := by simpa [gs1, gs0, List.append_assoc] using hext1
      have hacc_lt1 : acc < gs1.length := by rw [hext_gs1]; simp; omega
      have hadd_val : (ArithGate.add acc tIdx : ArithGate F n).valid gs1.length = true := by
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hacc_lt1, htIdx_lt⟩
      have hval2 : ArithDAG.gatesValidFrom 0 gs2 = true :=
        gatesValidFrom_snoc_here gs1 (.add acc tIdx) hval1 hadd_val
      have hsIdx_lt : gs1.length < gs2.length := by simp [gs2]
      have hsIdx_ev : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
          MvPolynomial.C MvPolynomial.X gs2).getD gs1.length 0 =
          accVal + MvPolynomial.C t.1 * (t.2.map B.evalFactor).prod := by
        rw [evalWires_snoc_getD_self, ArithGate.evalStep,
            hext_gs1, evalWires_append_prefix gs (gc :: ext1) hacc_lt, hacc_ev, ← hext_gs1, htIdx_ev]
      have hsIdx_var : varLe ((arithDAGVarWires gs2).getD gs1.length (fun _ => 0)) targetVar := by
        intro i
        rw [arithDAGVarWires_snoc_getD_self, arithGateVarStep,
            hext_gs1, arithDAGVarWires_prefix_getD gs (gc :: ext1) hacc_lt, ← hext_gs1]
        exact max_le (hacc_var i) (htIdx_var i)
      have hmk2 : ∀ j < gs2.length,
          IsMultiKicVec k ((arithDAGVarWires gs2).getD j (fun _ => 0)) := by
        intro j hj
        simp only [gs2, List.length_append, List.length_singleton] at hj
        by_cases hj_old : j < gs1.length
        · rw [arithDAGVarWires_prefix_getD gs1 [.add acc tIdx] hj_old]; exact hmk1 j hj_old
        · have hj_eq : j = gs1.length := by omega
          subst hj_eq; intro i
          exact (hsIdx_var i).trans (hk_target i)
      have hts2 : ∀ t' ∈ ts, t'.2.length ≤ 5 ∧
          varLe (fun i => (t'.2.map fun f => B.factorVar f i).sum) targetVar ∧
          ∀ f ∈ t'.2, match f with
            | .inl h =>
                idxMap h < gs2.length ∧
                (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs2).getD
                  (idxMap h) 0 = B.evalGate h ∧
                varLe ((arithDAGVarWires gs2).getD (idxMap h) (fun _ => 0)) (B.varsVec h)
            | .inr _ => True := by
        intro t' ht'
        have ht'_s := hts t' (List.mem_cons_of_mem _ ht')
        refine ⟨ht'_s.1, ht'_s.2.1, fun f hf => ?_⟩
        have hf_s := ht'_s.2.2 f hf
        cases f with
        | inl h =>
            rcases hf_s with ⟨hlt', hev', hvar'⟩
            have hext2 : gs2 = gs ++ (gc :: ext1 ++ [.add acc tIdx]) := by
              change gs1 ++ [.add acc tIdx] = _
              rw [hext_gs1]; simp [List.append_assoc]
            refine ⟨by rw [hext2]; simp; omega, ?_, ?_⟩
            · rw [hext2, evalWires_append_prefix gs _ hlt', hev']
            · rw [hext2, arithDAGVarWires_prefix_getD gs _ hlt']; exact hvar'
        | inr _ => trivial
      obtain ⟨⟨extR, hextR⟩, hlenR, hvalR, houtR, hevR, hvarR, hmkR⟩ :=
        emitTermsList_spec B idxMap k targetVar hk_target ts gs2 gs1.length
          (accVal + MvPolynomial.C t.1 * (t.2.map B.evalFactor).prod)
          hval2 hsIdx_lt hsIdx_ev hsIdx_var hmk2 hts2
      refine ⟨⟨gc :: ext1 ++ .add acc tIdx :: extR, ?_⟩, ?_, hvalR, houtR, ?_, hvarR, hmkR⟩
      · change (emitTermsList idxMap gs2 gs1.length ts).1 = _
        rw [hextR]
        change gs1 ++ [.add acc tIdx] ++ extR = _
        rw [hext_gs1]
        simp [List.append_assoc]
      · change (emitTermsList idxMap gs2 gs1.length ts).1.length ≤ gs.length + 12 * (ts.length + 1)
        have hgs0_len : gs0.length = gs.length + 1 := by simp [gs0]
        have hgs2_len : gs2.length = gs1.length + 1 := by simp [gs2]
        have hgs1_len : gs1.length ≤ gs0.length + 2 * t.2.length := hlen1
        have ht_len : t.2.length ≤ 5 := ht_spec.1
        omega
      · change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            (emitTermsList idxMap gs2 gs1.length ts).1).getD
            (emitTermsList idxMap gs2 gs1.length ts).2 0 = _
        rw [hevR]
        simp only [List.map_cons, List.sum_cons]
        ring

private theorem compileBalancedLoop_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (k : Nat) (hk : B.IsMultiKic k) :
    ∀ (order : List (Fin B.numGates)) (idxMap : Fin B.numGates → Nat) (gs : List (ArithGate F n))
      (done : List (Fin B.numGates)),
      order.Nodup →
      (order.Pairwise fun a b => B.rank a ≤ B.rank b) →
      (∀ x ∈ done, x ∉ order) →
      (∀ (x : Fin B.numGates) (y : Fin B.numGates), x ∈ order → B.rank y < B.rank x →
        y ∈ done ∨ y ∈ order) →
      ArithDAG.gatesValidFrom 0 gs = true →
      (∀ j < gs.length, IsMultiKicVec k ((arithDAGVarWires gs).getD j (fun _ => 0))) →
      (∀ x ∈ done,
        idxMap x < gs.length ∧
        (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
          (idxMap x) 0 = B.evalGate x ∧
        varLe ((arithDAGVarWires gs).getD (idxMap x) (fun _ => 0)) (B.varsVec x)) →
      let res := compileBalancedLoop B idxMap gs order
      ArithDAG.gatesValidFrom 0 res.1 = true ∧
      res.1.length ≤ gs.length + order.length * (1 + 12 * B.sumFaninBound) ∧
      (∀ j < res.1.length, IsMultiKicVec k ((arithDAGVarWires res.1).getD j (fun _ => 0))) ∧
      ∀ x, (x ∈ done ∨ x ∈ order) →
        res.2 x < res.1.length ∧
        (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X res.1).getD
          (res.2 x) 0 = B.evalGate x ∧
        varLe ((arithDAGVarWires res.1).getD (res.2 x) (fun _ => 0)) (B.varsVec x)
  | [], idxMap, gs, done, _, _, _, _, hval, hmk_gs, hdone => by
      refine ⟨hval, by simp [compileBalancedLoop], hmk_gs, ?_⟩
      intro x hx
      simp only [List.not_mem_nil, or_false] at hx
      exact hdone x hx
  | g :: rest, idxMap, gs, done, hnd, hpw, hdisj, hclosed, hval, hmk_gs, hdone => by
      simp only [List.nodup_cons, List.pairwise_cons] at hnd hpw
      let gz : ArithGate F n := .const 0
      let gs0 := gs ++ [gz]
      have hval0 : ArithDAG.gatesValidFrom 0 gs0 = true := gatesValidFrom_snoc_here gs gz hval rfl
      have hz_lt : gs.length < gs0.length := by simp [gs0]
      have hz_ev : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F)
          MvPolynomial.C MvPolynomial.X gs0).getD gs.length 0 = (0 : MvPolynomial (Fin n) F) := by
        rw [evalWires_snoc_getD_self]; simp [ArithGate.evalStep, gz]
      have hz_var : varLe ((arithDAGVarWires gs0).getD gs.length (fun _ => 0)) (B.varsVec g) := by
        intro i; rw [arithDAGVarWires_snoc_getD_self]; exact Nat.zero_le _
      have hmk0 : ∀ j < gs0.length,
          IsMultiKicVec k ((arithDAGVarWires gs0).getD j (fun _ => 0)) := by
        intro j hj
        simp only [gs0, List.length_append, List.length_singleton] at hj
        by_cases hj_old : j < gs.length
        · rw [arithDAGVarWires_prefix_getD gs [gz] hj_old]; exact hmk_gs j hj_old
        · have hj_eq : j = gs.length := by omega
          subst hj_eq; intro i
          exact (hz_var i).trans (hk g i)
      have hvg := B.valid g
      have hts0 : ∀ t ∈ B.gates g, t.2.length ≤ 5 ∧
          varLe (fun i => (t.2.map fun f => B.factorVar f i).sum) (B.varsVec g) ∧
          ∀ f ∈ t.2, match f with
            | .inl h =>
                idxMap h < gs0.length ∧
                (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs0).getD
                  (idxMap h) 0 = B.evalGate h ∧
                varLe ((arithDAGVarWires gs0).getD (idxMap h) (fun _ => 0)) (B.varsVec h)
            | .inr _ => True := by
        intro t ht
        have htm := hvg.2.2 t ht
        refine ⟨htm.1, htm.2.1, fun f hf => ?_⟩
        cases f with
        | inl h =>
            have hr_lt := (htm.2.2.2 (.inl h) hf).1
            have hmem := hclosed g h List.mem_cons_self hr_lt
            have hh_done : h ∈ done := by
              rcases hmem with hd | ho
              · exact hd
              · simp only [List.mem_cons] at ho
                rcases ho with rfl | hrest
                · omega
                · have := hpw.1 h hrest; omega
            rcases hdone h hh_done with ⟨hlt', hev', hvar'⟩
            refine ⟨by simp [gs0]; omega, ?_, ?_⟩
            · rw [evalWires_append_prefix gs [gz] hlt', hev']
            · rw [arithDAGVarWires_prefix_getD gs [gz] hlt']; exact hvar'
        | inr _ => trivial
      obtain ⟨⟨ext1, hext1⟩, hlen1, hval1, hout1, hev1, hvar1, hmk1⟩ :=
        emitTermsList_spec B idxMap k (B.varsVec g) (hk g) (B.gates g) gs0 gs.length 0
          hval0 hz_lt hz_ev hz_var hmk0 hts0
      let gs1 := (emitTermsList idxMap gs0 gs.length (B.gates g)).1
      let out := (emitTermsList idxMap gs0 gs.length (B.gates g)).2
      let idxMap' := fun x => if x = g then out else idxMap x
      have hext_gs1 : gs1 = gs ++ (gz :: ext1) := by simpa [gs1, gs0, List.append_assoc] using hext1
      have hdisj' : ∀ x ∈ g :: done, x ∉ rest := by
        intro x hx hr
        rcases List.mem_cons.mp hx with rfl | xd
        · exact hnd.1 hr
        · exact hdisj x xd (List.mem_cons_of_mem _ hr)
      have hclosed' : ∀ (x : Fin B.numGates) (y : Fin B.numGates),
          x ∈ rest → B.rank y < B.rank x → y ∈ g :: done ∨ y ∈ rest := by
        intro x y hx hlt
        rcases hclosed x y (List.mem_cons_of_mem _ hx) hlt with hd | ho
        · exact Or.inl (List.mem_cons_of_mem _ hd)
        · rcases List.mem_cons.mp ho with rfl | hrest
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hrest
      have hdone' : ∀ x ∈ g :: done,
          idxMap' x < gs1.length ∧
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs1).getD
            (idxMap' x) 0 = B.evalGate x ∧
          varLe ((arithDAGVarWires gs1).getD (idxMap' x) (fun _ => 0)) (B.varsVec x) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | xd
        · refine ⟨by simp only [idxMap', ↓reduceIte]; exact hout1, ?_, ?_⟩
          · simp only [idxMap', ↓reduceIte]
            rw [hev1, B.evalGate_eq, zero_add]
            rw [show (B.evalFactor : Fin B.numGates ⊕ Fin n → MvPolynomial (Fin n) F) =
              fun f => match f with | .inl h => B.evalGate h | .inr j => MvPolynomial.X j from
              funext fun f => by cases f <;> rfl]
          · simp only [idxMap', ↓reduceIte]; exact hvar1
        · have hxg : x ≠ g := fun heq => hdisj x xd (heq ▸ List.mem_cons_self)
          rcases hdone x xd with ⟨hlt', hev', hvar'⟩
          simp only [idxMap', hxg, ↓reduceIte]
          refine ⟨by rw [hext_gs1]; simp; omega, ?_, ?_⟩
          · rw [hext_gs1, evalWires_append_prefix gs (gz :: ext1) hlt', hev']
          · rw [hext_gs1, arithDAGVarWires_prefix_getD gs (gz :: ext1) hlt']; exact hvar'
      obtain ⟨hvalR, hlenR, hmkR, hxR⟩ := compileBalancedLoop_spec B k hk rest idxMap' gs1 (g :: done)
        hnd.2 hpw.2 hdisj' hclosed' hval1 hmk1 hdone'
      refine ⟨hvalR, ?_, hmkR, fun x hx => ?_⟩
      · have hgs0_len : gs0.length = gs.length + 1 := by simp [gs0]
        have hg_len : (B.gates g).length ≤ B.sumFaninBound := hvg.1
        change (compileBalancedLoop B idxMap' gs1 rest).1.length ≤
          gs.length + (rest.length + 1) * (1 + 12 * B.sumFaninBound)
        have hstep_len : gs1.length ≤ gs.length + (1 + 12 * B.sumFaninBound) := by
          change (emitTermsList idxMap gs0 gs.length (B.gates g)).1.length ≤ _
          omega
        have hmul : (rest.length + 1) * (1 + 12 * B.sumFaninBound) =
            rest.length * (1 + 12 * B.sumFaninBound) + (1 + 12 * B.sumFaninBound) := by ring
        omega
      · exact hxR x (by
          rcases hx with hd | ho
          · exact Or.inl (List.mem_cons_of_mem _ hd)
          · rcases List.mem_cons.mp ho with rfl | hrest
            · exact Or.inl List.mem_cons_self
            · exact Or.inr hrest)

/-- **Full Specification of `balancedSumProdToArithDAG`:** compiling `B : BalancedSumProdDAG F n`
yields a well-formed syntactically multi-`k`-ic binary `ArithDAG F n` computing the same formal
polynomial `toMvPoly`, with binary gate count `≤ B.numGates * (1 + 12 * B.sumFaninBound)`. -/
theorem balancedSumProdToArithDAG_spec {F : Type} [CommSemiring F] {n : Nat}
    (B : BalancedSumProdDAG F n) (k : Nat) (hk : B.IsMultiKic k) :
    (balancedSumProdToArithDAG B).WellFormed ∧
    (balancedSumProdToArithDAG B).size ≤ B.numGates * (1 + 12 * B.sumFaninBound) ∧
    (balancedSumProdToArithDAG B).toMvPoly = B.toMvPoly ∧
    ArithDAGIsMultiKic (balancedSumProdToArithDAG B) k := by
  let order := rankSort B (List.finRange B.numGates)
  have hnd : order.Nodup := nodup_rankSort B (List.finRange B.numGates) (List.nodup_finRange B.numGates)
  have hpw : order.Pairwise fun a b => B.rank a ≤ B.rank b :=
    pairwise_rankSort B (List.finRange B.numGates)
  have hclosed : ∀ (x y : Fin B.numGates), x ∈ order → B.rank y < B.rank x →
      y ∈ ([] : List (Fin B.numGates)) ∨ y ∈ order := fun _ y _ _ =>
    Or.inr ((mem_rankSort B (List.finRange B.numGates) y).mpr (List.mem_finRange y))
  obtain ⟨hval, hlen, hmk, hx⟩ := compileBalancedLoop_spec B k hk order (fun _ => 0) [] []
    hnd hpw (fun _ h => by simp at h) hclosed rfl (fun _ h => by simp at h)
    (fun _ h => by simp at h)
  have hout_mem : B.output ∈ ([] : List (Fin B.numGates)) ∨ B.output ∈ order :=
    Or.inr ((mem_rankSort B (List.finRange B.numGates) B.output).mpr (List.mem_finRange B.output))
  obtain ⟨hout_lt, hout_ev, _⟩ := hx B.output hout_mem
  have hwf : (balancedSumProdToArithDAG B).WellFormed := ⟨hval, hout_lt⟩
  have hmk_dag : ArithDAGIsMultiKic (balancedSumProdToArithDAG B) k := by
    refine ⟨hwf, fun v hv => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hj_lt : j < (balancedSumProdToArithDAG B).gates.length := by
      simpa [arithDAGVarWires_length] using hj
    let vs := arithDAGVarWires (balancedSumProdToArithDAG B).gates
    change IsMultiKicVec k vs[j]
    have hget : vs[j]'hj = vs.getD j (fun _ => 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [hget]
    exact hmk j hj_lt
  refine ⟨hwf, ?_, ?_, hmk_dag⟩
  · have hlen_ord : order.length = B.numGates := by
      rw [rankSort_length, List.length_finRange]
    simpa [balancedSumProdToArithDAG, ArithDAG.size, hlen_ord] using hlen
  · simpa [balancedSumProdToArithDAG, ArithDAG.toMvPoly, ArithDAG.evalRing,
      BalancedSumProdDAG.toMvPoly] using hout_ev

end BalancedSumProdDAG

/-! ## Section 3: Balanced Multi-`k`-ic Compilation (`Theorem 5.1`, `[KOS19-E1, E2, E5, E6]`) -/

private theorem arithDAG_gate_bounds_mul {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    {w l r : Nat} (hw : w < gs.length) (hgw : gs[w]? = some (.mul l r)) :
    l < w ∧ r < w ∧ l < gs.length ∧ r < gs.length := by
  have hgv := arithDAG_gatesValidFrom_zero gs hval hw
  have hget : gs[w]? = some gs[w] := List.getElem?_eq_getElem hw
  have hgw' : gs[w] = .mul l r := Option.some.inj (hget.symm.trans hgw)
  rw [hgw'] at hgv
  simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
  exact ⟨hgv.1, hgv.2, hgv.1.trans hw, hgv.2.trans hw⟩

private theorem arithDAG_gate_bounds_add {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    {w l r : Nat} (hw : w < gs.length) (hgw : gs[w]? = some (.add l r)) :
    l < w ∧ r < w ∧ l < gs.length ∧ r < gs.length := by
  have hgv := arithDAG_gatesValidFrom_zero gs hval hw
  have hget : gs[w]? = some gs[w] := List.getElem?_eq_getElem hw
  have hgw' : gs[w] = .add l r := Option.some.inj (hget.symm.trans hgw)
  rw [hgw'] at hgv
  simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
  exact ⟨hgv.1, hgv.2, hgv.1.trans hw, hgv.2.trans hw⟩

private theorem varVecAt_mul_here {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) {w l r : Nat} (hg : gs[w]? = some (.mul l r))
    (hl : l < w) (hr : r < w) :
    varVecAt gs w = varAdd (varVecAt gs l) (varVecAt gs r) := by
  rw [varVecAt, hg]; simp only [hl, hr, and_self, ↓reduceDIte]

private theorem varVecAt_add_here {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) {w l r : Nat} (hg : gs[w]? = some (.add l r))
    (hl : l < w) (hr : r < w) :
    varVecAt gs w = varMax (varVecAt gs l) (varVecAt gs r) := by
  rw [varVecAt, hg]; simp only [hl, hr, ↓reduceDIte]

private theorem rightmostReachable_mul_here {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) {w v l r : Nat} (hwv : w ≠ v)
    (hg : gs[w]? = some (.mul l r)) (hr : r < w) :
    rightmostReachable gs w v = rightmostReachable gs r v := by
  rw [rightmostReachable]; simp only [hwv, ↓reduceIte, hg, hr, ↓reduceDIte]

private theorem quotVarVecAt_mul_here {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) {w v l r : Nat} (hwv : w ≠ v)
    (hg : gs[w]? = some (.mul l r)) (hl : l < w) (hr : r < w) :
    quotVarVecAt gs w v =
      if rightmostReachable gs r v then varAdd (varVecAt gs l) (quotVarVecAt gs r v)
      else fun _ => 0 := by
  rw [quotVarVecAt]; simp only [hwv, ↓reduceIte, hg, hl, hr, and_self, ↓reduceDIte]

private theorem quotVarVecAt_add_here {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) {w v l r : Nat} (hwv : w ≠ v)
    (hg : gs[w]? = some (.add l r)) (hl : l < w) (hr : r < w) :
    quotVarVecAt gs w v = varMax (quotVarVecAt gs l v) (quotVarVecAt gs r v) := by
  rw [quotVarVecAt]; simp only [hwv, ↓reduceIte, hg, hl, hr, ↓reduceDIte]

private theorem quotVarVec_le_varVec {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    {u v : Nat} (hu : u < gs.length) (hv : v < gs.length) :
    varLe (quotVarVecAt gs u v) (varVecAt gs u) := by
  by_cases hreach : rightmostReachable gs u v = true
  · have hobs := kos19_obs27_ptree gs hval hu hv hreach
    intro i
    have hi := hobs i
    dsimp only [varAdd] at hi
    omega
  · have hrf : rightmostReachable gs u v = false := Bool.eq_false_iff.mpr hreach
    have hemp : allSnippedTrees gs v u = [] := by
      by_contra hne
      have ht := (rightmostReachable_iff_snipped_nonempty gs hval v u hu).mpr hne
      rw [ht] at hrf; cases hrf
    intro i
    rw [kos19_quotVarVec_eq_sup_snipped gs hval v u hu i, hemp]
    simp

private theorem sum_map_varSingle_eq_count {N n : Nat} (varsVec : Fin N → (Fin n → Nat))
    (xs : List (Fin n)) (i : Fin n) :
    ((xs.map Sum.inr).map fun f => factorVarVec varsVec f i).sum = xs.count i := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.count_cons, ih]
      dsimp only [factorVarVec]
      by_cases hai : a = i
      · subst hai; simp [varSingle, Nat.add_comm]
      · simp [varSingle, hai, Ne.symm hai]

private theorem frontierMul_length_le {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (m u : Nat) :
    (frontierMul gs m u).length ≤ gs.length := by
  unfold frontierMul
  exact (List.length_filter_le _ _).trans (by simp)

private theorem frontierAdd_length_le {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (m u : Nat) :
    (frontierAdd gs m u).length ≤ 2 * gs.length := by
  unfold frontierAdd
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ 2 fun k hk => ?_).trans (by simp [smul_eq_mul, Nat.mul_comm])
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hk
  by_cases hrc : rightmostReachable gs u w = true
  · simp only [hrc, ↓reduceIte]
    cases gs[w]? with
    | none => simp
    | some g => cases g with
      | const _ | var _ | mul _ _ => simp
      | add l r =>
          dsimp only
          by_cases hm : m ≤ varCard (varVecAt gs w)
          · simp only [hm, ↓reduceIte, List.length_append]
            by_cases h1 : varCard (varVecAt gs l) < m <;>
              by_cases h2 : varCard (varVecAt gs r) < m <;> simp [h1, h2]
          · simp [hm]
  · simp [Bool.eq_false_iff.mpr hrc]

private theorem frontierQuotMul_length_le {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (m u v : Nat) :
    (frontierQuotMul gs m u v).length ≤ gs.length := by
  unfold frontierQuotMul
  exact (List.length_filter_le _ _).trans (by simp)

private theorem frontierQuotAdd_length_le {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (m u v : Nat) :
    (frontierQuotAdd gs m u v).length ≤ 2 * gs.length := by
  unfold frontierQuotAdd
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ 2 fun k hk => ?_).trans (by simp [smul_eq_mul, Nat.mul_comm])
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hk
  by_cases hrc : (rightmostReachable gs u w && rightmostReachable gs w v && decide (w ≠ v)) = true
  · simp only [hrc, ↓reduceIte]
    cases gs[w]? with
    | none => simp
    | some g => cases g with
      | const _ | var _ | mul _ _ => simp
      | add l r =>
          dsimp only
          by_cases hm : m ≤ varCard (quotVarVecAt gs w v)
          · simp only [hm, ↓reduceIte, List.length_append]
            by_cases h1 : (rightmostReachable gs l v &&
                decide (varCard (quotVarVecAt gs l v) < m)) = true <;>
              by_cases h2 : (rightmostReachable gs r v &&
                decide (varCard (quotVarVecAt gs r v) < m)) = true <;>
              simp [h1, h2]
          · simp [hm]
  · have hrcf : (rightmostReachable gs u w && rightmostReachable gs w v && decide (w ≠ v)) = false :=
      Bool.eq_false_iff.mpr hrc
    simp only [hrcf, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_le]

private theorem mem_frontierAdd_spec {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (m u : Nat) {p : Nat × PortSide}
    (hp : p ∈ frontierAdd gs m u) :
    p.1 < gs.length ∧ rightmostReachable gs u p.1 = true ∧
    ∃ l r, gs[p.1]? = some (.add l r) ∧ m ≤ varCard (varVecAt gs p.1) ∧
      varCard (varVecAt gs (portChild gs p.1 p.2)) < m ∧
      (portChild gs p.1 p.2 = l ∨ portChild gs p.1 p.2 = r) := by
  unfold frontierAdd at hp
  obtain ⟨w, hw, hp_in⟩ := List.mem_flatMap.mp hp
  have hw_lt : w < gs.length := List.mem_range.mp hw
  by_cases hrc : rightmostReachable gs u w = true
  · simp only [hrc, ↓reduceIte] at hp_in
    cases hgw : gs[w]? with
    | none => simp [hgw] at hp_in
    | some g => cases g with
      | const _ | var _ | mul _ _ => simp [hgw] at hp_in
      | add l r =>
          simp only [hgw] at hp_in
          by_cases hmw : m ≤ varCard (varVecAt gs w)
          · simp only [hmw, ↓reduceIte, List.mem_append] at hp_in
            rcases hp_in with hL | hR
            · by_cases h1 : varCard (varVecAt gs l) < m
              · simp only [h1, ↓reduceIte, List.mem_singleton] at hL; subst hL
                exact ⟨hw_lt, hrc, l, r, hgw, hmw, by simpa [portChild, hgw] using h1,
                  Or.inl (by rw [portChild, hgw])⟩
              · simp [h1] at hL
            · by_cases h2 : varCard (varVecAt gs r) < m
              · simp only [h2, ↓reduceIte, List.mem_singleton] at hR; subst hR
                exact ⟨hw_lt, hrc, l, r, hgw, hmw, by simpa [portChild, hgw] using h2,
                  Or.inr (by rw [portChild, hgw])⟩
              · simp [h2] at hR
          · simp [hmw] at hp_in
  · simp [Bool.eq_false_iff.mpr hrc] at hp_in

private theorem mem_frontierQuotAdd_spec {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (m u v : Nat) {p : Nat × PortSide}
    (hp : p ∈ frontierQuotAdd gs m u v) :
    p.1 < gs.length ∧ rightmostReachable gs u p.1 = true ∧
    rightmostReachable gs p.1 v = true ∧ p.1 ≠ v ∧
    ∃ l r, gs[p.1]? = some (.add l r) ∧ m ≤ varCard (quotVarVecAt gs p.1 v) ∧
      rightmostReachable gs (portChild gs p.1 p.2) v = true ∧
      varCard (quotVarVecAt gs (portChild gs p.1 p.2) v) < m ∧
      (portChild gs p.1 p.2 = l ∨ portChild gs p.1 p.2 = r) := by
  unfold frontierQuotAdd at hp
  obtain ⟨w, hw, hp_in⟩ := List.mem_flatMap.mp hp
  have hw_lt : w < gs.length := List.mem_range.mp hw
  by_cases hrc : (rightmostReachable gs u w && rightmostReachable gs w v && decide (w ≠ v)) = true
  · simp only [hrc, ↓reduceIte] at hp_in
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrc
    cases hgw : gs[w]? with
    | none => simp [hgw] at hp_in
    | some g => cases g with
      | const _ | var _ | mul _ _ => simp [hgw] at hp_in
      | add l r =>
          simp only [hgw] at hp_in
          by_cases hmw : m ≤ varCard (quotVarVecAt gs w v)
          · simp only [hmw, ↓reduceIte, List.mem_append] at hp_in
            rcases hp_in with hL | hR
            · by_cases h1 : (rightmostReachable gs l v && decide (varCard (quotVarVecAt gs l v) < m)) = true
              · simp only [h1, ↓reduceIte, List.mem_singleton] at hL; subst hL
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                exact ⟨hw_lt, hrc.1.1, hrc.1.2, hrc.2, l, r, hgw, hmw,
                  by simpa [portChild, hgw] using h1.1, by simpa [portChild, hgw] using h1.2,
                  Or.inl (by rw [portChild, hgw])⟩
              · have h1f : (rightmostReachable gs l v &&
                    decide (varCard (quotVarVecAt gs l v) < m)) = false :=
                  Bool.eq_false_iff.mpr h1
                simp [h1f] at hL
            · by_cases h2 : (rightmostReachable gs r v && decide (varCard (quotVarVecAt gs r v) < m)) = true
              · simp only [h2, ↓reduceIte, List.mem_singleton] at hR; subst hR
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                exact ⟨hw_lt, hrc.1.1, hrc.1.2, hrc.2, l, r, hgw, hmw,
                  by simpa [portChild, hgw] using h2.1, by simpa [portChild, hgw] using h2.2,
                  Or.inr (by rw [portChild, hgw])⟩
              · have h2f : (rightmostReachable gs r v &&
                    decide (varCard (quotVarVecAt gs r v) < m)) = false :=
                  Bool.eq_false_iff.mpr h2
                simp [h2f] at hR
          · simp [hmw] at hp_in
  · have hrcf : (rightmostReachable gs u w && rightmostReachable gs w v && decide (w ≠ v)) = false :=
      Bool.eq_false_iff.mpr hrc
    rw [hrcf] at hp_in
    simp at hp_in

private def valIdx (s u : Nat) (hs : 1 ≤ s) : Fin (s + s * s) :=
  if hu : u < s then ⟨u, by omega⟩ else ⟨0, by omega⟩

private def quotIdx (s u v : Nat) (hs : 1 ≤ s) : Fin (s + s * s) :=
  if hu : u < s then
    if hv : v < s then
      ⟨s + (u * s + v), by
        have h1 : u + 1 ≤ s := hu
        have h2 : (u + 1) * s ≤ s * s := Nat.mul_le_mul_right s h1
        have h3 : u * s + s ≤ s * s := by simpa [Nat.succ_mul] using h2
        omega⟩
    else ⟨0, by omega⟩
  else ⟨0, by omega⟩

private def decodeBalIdx (s : Nat) (g : Fin (s + s * s)) : Nat ⊕ (Nat × Nat) :=
  if g.1 < s then .inl g.1
  else
    let d := g.1 - s
    .inr (d / s, d % s)

private theorem decodeBalIdx_valIdx {s u : Nat} (hs : 1 ≤ s) (hu : u < s) :
    decodeBalIdx s (valIdx s u hs) = .inl u := by
  simp [decodeBalIdx, valIdx, hu]

private theorem decodeBalIdx_quotIdx {s u v : Nat} (hs : 1 ≤ s) (hu : u < s) (hv : v < s) :
    decodeBalIdx s (quotIdx s u v hs) = .inr (u, v) := by
  simp only [decodeBalIdx, quotIdx, hu, hv, ↓reduceDIte]
  have hnot : ¬ s + (u * s + v) < s := by omega
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
  congr 1
  have hq : (u * s + v) / s = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hv, Nat.zero_add]
  have hr : (u * s + v) % s = v := by
    rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hv]
  ext <;> simp [hq, hr]

private theorem decodeBalIdx_spec {s : Nat} (hs : 1 ≤ s) (g : Fin (s + s * s)) :
    (∃ u, u < s ∧ g = valIdx s u hs ∧ decodeBalIdx s g = .inl u) ∨
    (∃ u, u < s ∧ ∃ v, v < s ∧ g = quotIdx s u v hs ∧ decodeBalIdx s g = .inr (u, v)) := by
  by_cases hlt : g.1 < s
  · refine Or.inl ⟨g.1, hlt, ?_, ?_⟩
    · ext; simp [valIdx, hlt]
    · simp [decodeBalIdx, hlt]
  · let d := g.1 - s
    let u := d / s
    let v := d % s
    have hd_lt : d < s * s := by omega
    have hu : u < s := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hd_lt)
    have hv : v < s := Nat.mod_lt _ hs
    refine Or.inr ⟨u, hu, v, hv, ?_, ?_⟩
    · ext
      simp only [quotIdx, hu, hv, ↓reduceDIte]
      have hdm : u * s + v = d := by
        simpa [Nat.mul_comm, u, v] using Nat.div_add_mod d s
      omega
    · simp [decodeBalIdx, hlt, d, u, v]

private def balVarsVec {F : Type} {n : Nat} (gs : List (ArithGate F n))
    (g : Fin (gs.length + gs.length * gs.length)) : Fin n → Nat :=
  match decodeBalIdx gs.length g with
  | .inl u => varVecAt gs u
  | .inr (u, v) => quotVarVecAt gs u v

private theorem balVarsVec_valIdx {F : Type} {n : Nat} (gs : List (ArithGate F n))
    {u : Nat} (hs : 1 ≤ gs.length) (hu : u < gs.length) :
    balVarsVec gs (valIdx gs.length u hs) = varVecAt gs u := by
  simp [balVarsVec, decodeBalIdx_valIdx hs hu]

private theorem balVarsVec_quotIdx {F : Type} {n : Nat} (gs : List (ArithGate F n))
    {u v : Nat} (hs : 1 ≤ gs.length) (hu : u < gs.length) (hv : v < gs.length) :
    balVarsVec gs (quotIdx gs.length u v hs) = quotVarVecAt gs u v := by
  simp [balVarsVec, decodeBalIdx_quotIdx hs hu hv]

private def balRank {F : Type} {n : Nat} (gs : List (ArithGate F n))
    (g : Fin (gs.length + gs.length * gs.length)) : Nat :=
  varCard (balVarsVec gs g) + 1

private noncomputable def targetGatePoly {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (g : Fin (gs.length + gs.length * gs.length)) :
    MvPolynomial (Fin n) F :=
  match decodeBalIdx gs.length g with
  | .inl u => wirePolyRec gs u
  | .inr (u, v) => gateQuot gs u v

private def frontier42Terms {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hs : 1 ≤ gs.length) (u : Nat) :
    List (F × List (Fin (gs.length + gs.length * gs.length) ⊕ Fin n)) :=
  let m := (varCard (varVecAt gs u) + 1) / 2
  ((frontierMul gs m u).map fun w =>
    ((1 : F),
      [.inl (quotIdx gs.length u w hs),
       .inl (valIdx gs.length (portChild gs w .L) hs),
       .inl (valIdx gs.length (portChild gs w .R) hs)])) ++
  ((frontierAdd gs m u).map fun p =>
    ((1 : F),
      [.inl (quotIdx gs.length u p.1 hs),
       .inl (valIdx gs.length (portChild gs p.1 p.2) hs)]))

private noncomputable def expandLeftChild {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hs : 1 ≤ gs.length) (cap l : Nat) :
    List (F × List (Fin (gs.length + gs.length * gs.length) ⊕ Fin n)) :=
  if varCard (varVecAt gs l) ≤ cap / 2 then
    [((1 : F), [.inl (valIdx gs.length l hs)])]
  else if varCard (varVecAt gs l) ≤ 2 then
    (expandLe2 (wirePolyRec gs l) (varVecAt gs l)).map fun t => (t.1, t.2.map Sum.inr)
  else
    frontier42Terms gs hs l

private noncomputable def frontier43Terms {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hs : 1 ≤ gs.length) (u v : Nat) :
    List (F × List (Fin (gs.length + gs.length * gs.length) ⊕ Fin n)) :=
  let cap := varCard (quotVarVecAt gs u v)
  let m := (cap + 1) / 2
  ((frontierQuotMul gs m u v).flatMap fun w =>
    (expandLeftChild gs hs cap (portChild gs w .L)).map fun t =>
      (t.1,
        [.inl (quotIdx gs.length u w hs)] ++ t.2 ++
        [.inl (quotIdx gs.length (portChild gs w .R) v hs)])) ++
  ((frontierQuotAdd gs m u v).map fun p =>
    ((1 : F),
      [.inl (quotIdx gs.length u p.1 hs),
       .inl (quotIdx gs.length (portChild gs p.1 p.2) v hs)]))

private theorem frontier42Terms_length_le {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (ArithGate F n)) (hs : 1 ≤ gs.length) (u : Nat) :
    (frontier42Terms gs hs u).length ≤ 3 * gs.length := by
  unfold frontier42Terms
  rw [List.length_append, List.length_map, List.length_map]
  have h1 := frontierMul_length_le gs ((varCard (varVecAt gs u) + 1) / 2) u
  have h2 := frontierAdd_length_le gs ((varCard (varVecAt gs u) + 1) / 2) u
  omega

private theorem frontier42Terms_spec {F : Type} [CommSemiring F] {n : Nat}
    (R : ArithDAG F n) (hWF : R.WellFormed) (hRH : IsRightHeavy R)
    (hs : 1 ≤ R.gates.length) {u : Nat} (hu : u < R.gates.length)
    (hu3 : 3 ≤ varCard (varVecAt R.gates u)) :
    (frontier42Terms R.gates hs u).length ≤ 3 * R.gates.length ∧
    (∀ term ∈ frontier42Terms R.gates hs u,
      term.2.length ≤ 3 ∧
      varLe (fun i => (term.2.map fun f => factorVarVec (balVarsVec R.gates) f i).sum)
        (varVecAt R.gates u) ∧
      ∀ f ∈ term.2, match f with
        | .inl h => varCard (balVarsVec R.gates h) ≤ varCard (varVecAt R.gates u) / 2
        | .inr _ => True) ∧
    (∀ (ev : Fin (R.gates.length + R.gates.length * R.gates.length) → MvPolynomial (Fin n) F),
      (∀ h, balRank R.gates h ≤ varCard (varVecAt R.gates u) → ev h = targetGatePoly R.gates h) →
      ((frontier42Terms R.gates hs u).map fun term =>
        MvPolynomial.C term.1 * (term.2.map fun f =>
          match f with | .inl h => ev h | .inr j => MvPolynomial.X j).prod).sum =
        wirePolyRec R.gates u) := by
  have hm2 : 2 ≤ (varCard (varVecAt R.gates u) + 1) / 2 := by
    have : 3 ≤ varCard (varVecAt R.gates u) := hu3
    omega
  have hterm_prop :
      ∀ term ∈ frontier42Terms R.gates hs u,
        term.2.length ≤ 3 ∧
        varLe (fun i => (term.2.map fun f => factorVarVec (balVarsVec R.gates) f i).sum)
          (varVecAt R.gates u) ∧
        ∀ f ∈ term.2, match f with
          | .inl h => varCard (balVarsVec R.gates h) ≤ varCard (varVecAt R.gates u) / 2
          | .inr _ => True := by
    intro term ht
    unfold frontier42Terms at ht
    rw [List.mem_append] at ht
    rcases ht with hm_mem | ha_mem
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm_mem
      unfold frontierMul at hw
      rw [List.mem_filter, Bool.and_eq_true] at hw
      have hw_lt : w < R.gates.length := List.mem_range.mp hw.1
      have hreach : rightmostReachable R.gates u w = true := hw.2.1
      have hmatch := hw.2.2
      split at hmatch
      · rename_i l r hgw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
        obtain ⟨hl_w, hr_w, hl_lt, hr_lt⟩ := arithDAG_gate_bounds_mul R.gates hWF.1 hw_lt hgw
        have hL : portChild R.gates w .L = l := by rw [portChild, hgw]
        have hR : portChild R.gates w .R = r := by rw [portChild, hgw]
        have hrh_w : varCard (varVecAt R.gates l) ≤ varCard (varVecAt R.gates r) := by
          have hget_w : R.gates[w] = .mul l r :=
            Option.some.inj ((List.getElem?_eq_getElem hw_lt).symm.trans hgw)
          have h1 := hRH w hw_lt l r hget_w
          unfold arithDAGVar at h1
          rwa [← varVecAt_eq_arithDAGVarWires R.gates hWF.1 l hl_lt,
               ← varVecAt_eq_arithDAGVarWires R.gates hWF.1 r hr_lt] at h1
        have hobs := kos19_obs27_ptree R.gates hWF.1 hu hw_lt hreach
        have hw_vec : varVecAt R.gates w = varAdd (varVecAt R.gates l) (varVecAt R.gates r) :=
          varVecAt_mul_here R.gates hgw hl_w hr_w
        have hcard_obs := varCard_le_of_varLe hobs
        rw [varCard_add] at hcard_obs
        have hquw_card : varCard (quotVarVecAt R.gates u w) ≤ varCard (varVecAt R.gates u) / 2 := by
          omega
        have hl_card : varCard (varVecAt R.gates l) ≤ varCard (varVecAt R.gates u) / 2 := by omega
        have hr_card : varCard (varVecAt R.gates r) ≤ varCard (varVecAt R.gates u) / 2 := by omega
        refine ⟨by simp, fun i => ?_, fun f hf => ?_⟩
        · simp only [hL, hR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            factorVarVec, balVarsVec_quotIdx R.gates hs hu hw_lt,
            balVarsVec_valIdx R.gates hs hl_lt, balVarsVec_valIdx R.gates hs hr_lt, add_zero]
          have hi := hobs i
          rw [hw_vec] at hi
          dsimp only [varAdd] at hi
          omega
        · simp only [hL, hR, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · simpa [balVarsVec_quotIdx R.gates hs hu hw_lt] using hquw_card
          · simpa [balVarsVec_valIdx R.gates hs hl_lt] using hl_card
          · simpa [balVarsVec_valIdx R.gates hs hr_lt] using hr_card
      · simp at hmatch
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨hw_lt, hrc, l, r, hgw, hmw, hlt_c, hlr⟩ := mem_frontierAdd_spec R.gates _ u hp
      obtain ⟨hl_w, hr_w, hl_lt, hr_lt⟩ := arithDAG_gate_bounds_add R.gates hWF.1 hw_lt hgw
      have hvw : varVecAt R.gates p.1 = varMax (varVecAt R.gates l) (varVecAt R.gates r) :=
        varVecAt_add_here R.gates hgw hl_w hr_w
      have hobs := kos19_obs27_ptree R.gates hWF.1 hu hw_lt hrc
      have hcard_obs := varCard_le_of_varLe hobs
      rw [varCard_add] at hcard_obs
      have hquw_card : varCard (quotVarVecAt R.gates u p.1) ≤ varCard (varVecAt R.gates u) / 2 := by
        omega
      have hc_lt : portChild R.gates p.1 p.2 < R.gates.length := by
        rcases hlr with hL | hR <;> [rw [hL]; rw [hR]] <;> assumption
      have hle_c : varLe (varVecAt R.gates (portChild R.gates p.1 p.2)) (varVecAt R.gates p.1) := by
        intro i; rw [hvw]
        rcases hlr with hL | hR
        · rw [hL]; exact le_max_left _ _
        · rw [hR]; exact le_max_right _ _
      have hc_card : varCard (varVecAt R.gates (portChild R.gates p.1 p.2)) ≤
          varCard (varVecAt R.gates u) / 2 := by omega
      refine ⟨by simp, fun i => ?_, fun f hf => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          factorVarVec, balVarsVec_quotIdx R.gates hs hu hw_lt,
          balVarsVec_valIdx R.gates hs hc_lt, add_zero]
        have hi := hobs i
        have hci := hle_c i
        dsimp only [varAdd] at hi
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · simpa [balVarsVec_quotIdx R.gates hs hu hw_lt] using hquw_card
        · simpa [balVarsVec_valIdx R.gates hs hc_lt] using hc_card
  refine ⟨frontier42Terms_length_le R.gates hs u, hterm_prop, ?_⟩
  intro ev hev
  have hdecomp := kos19_lemma41_val_decomp R.gates hWF.1 hm2 u hu (by omega)
  rw [hdecomp]
  unfold frontier42Terms
  rw [List.map_append, List.sum_append]
  congr 1
  · rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
    have hmem : ((1 : F),
        [.inl (quotIdx R.gates.length u w hs),
         .inl (valIdx R.gates.length (portChild R.gates w .L) hs),
         .inl (valIdx R.gates.length (portChild R.gates w .R) hs)]) ∈ frontier42Terms R.gates hs u := by
      unfold frontier42Terms
      exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
    have htp := (hterm_prop _ hmem).2.2
    unfold frontierMul at hw
    rw [List.mem_filter, Bool.and_eq_true] at hw
    have hw_lt : w < R.gates.length := List.mem_range.mp hw.1
    have hmatch := hw.2.2
    split at hmatch
    · rename_i l r hgw
      obtain ⟨_, _, hl_lt, hr_lt⟩ := arithDAG_gate_bounds_mul R.gates hWF.1 hw_lt hgw
      have hL : portChild R.gates w .L = l := by rw [portChild, hgw]
      have hR : portChild R.gates w .R = r := by rw [portChild, hgw]
      have heq1 : ev (quotIdx R.gates.length u w hs) = gateQuot R.gates u w := by
        have hc := htp (.inl (quotIdx R.gates.length u w hs)) (by simp)
        have hrk : balRank R.gates (quotIdx R.gates.length u w hs) ≤ varCard (varVecAt R.gates u) := by
          unfold balRank; omega
        have he1 := hev _ hrk
        dsimp only [targetGatePoly] at he1
        rw [decodeBalIdx_quotIdx hs hu hw_lt] at he1
        exact he1
      have heq2 : ev (valIdx R.gates.length (portChild R.gates w .L) hs) =
          wirePolyRec R.gates (portChild R.gates w .L) := by
        have hc := htp (.inl (valIdx R.gates.length (portChild R.gates w .L) hs)) (by simp)
        have hrk : balRank R.gates (valIdx R.gates.length (portChild R.gates w .L) hs) ≤
            varCard (varVecAt R.gates u) := by
          unfold balRank; omega
        have he2 := hev _ hrk
        dsimp only [targetGatePoly] at he2
        rw [hL] at he2 ⊢
        rw [decodeBalIdx_valIdx hs hl_lt] at he2
        exact he2
      have heq3 : ev (valIdx R.gates.length (portChild R.gates w .R) hs) =
          wirePolyRec R.gates (portChild R.gates w .R) := by
        have hc := htp (.inl (valIdx R.gates.length (portChild R.gates w .R) hs)) (by simp)
        have hrk : balRank R.gates (valIdx R.gates.length (portChild R.gates w .R) hs) ≤
            varCard (varVecAt R.gates u) := by
          unfold balRank; omega
        have he3 := hev _ hrk
        dsimp only [targetGatePoly] at he3
        rw [hR] at he3 ⊢
        rw [decodeBalIdx_valIdx hs hr_lt] at he3
        exact he3
      rw [hL] at heq2
      rw [hR] at heq3
      simp only [Function.comp_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, map_one, one_mul, heq1, heq2, heq3, hL, hR, mul_assoc]
    · simp at hmatch
  · rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have hmem : ((1 : F),
        [.inl (quotIdx R.gates.length u p.1 hs),
         .inl (valIdx R.gates.length (portChild R.gates p.1 p.2) hs)]) ∈
        frontier42Terms R.gates hs u := by
      unfold frontier42Terms
      exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have htp := (hterm_prop _ hmem).2.2
    obtain ⟨hw_lt, _, l, r, hgw, _, _, hlr⟩ := mem_frontierAdd_spec R.gates _ u hp
    obtain ⟨_, _, hl_lt, hr_lt⟩ := arithDAG_gate_bounds_add R.gates hWF.1 hw_lt hgw
    have hc_lt : portChild R.gates p.1 p.2 < R.gates.length := by
      rcases hlr with hL | hR <;> [rw [hL]; rw [hR]] <;> assumption
    have heq1 : ev (quotIdx R.gates.length u p.1 hs) = gateQuot R.gates u p.1 := by
      have hc := htp (.inl (quotIdx R.gates.length u p.1 hs)) (by simp)
      have hrk : balRank R.gates (quotIdx R.gates.length u p.1 hs) ≤
          varCard (varVecAt R.gates u) := by
        unfold balRank; omega
      have he1 := hev _ hrk
      dsimp only [targetGatePoly] at he1
      rw [decodeBalIdx_quotIdx hs hu hw_lt] at he1
      exact he1
    have heq2 : ev (valIdx R.gates.length (portChild R.gates p.1 p.2) hs) =
        wirePolyRec R.gates (portChild R.gates p.1 p.2) := by
      have hc := htp (.inl (valIdx R.gates.length (portChild R.gates p.1 p.2) hs)) (by simp)
      have hrk : balRank R.gates (valIdx R.gates.length (portChild R.gates p.1 p.2) hs) ≤
          varCard (varVecAt R.gates u) := by
        unfold balRank; omega
      have he2 := hev _ hrk
      dsimp only [targetGatePoly] at he2
      rw [decodeBalIdx_valIdx hs hc_lt] at he2
      exact he2
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, map_one, one_mul, heq1, heq2]

private theorem expandLeftChild_spec {F : Type} [CommSemiring F] {n : Nat}
    (R : ArithDAG F n) (hWF : R.WellFormed) (hRH : IsRightHeavy R)
    (hs : 1 ≤ R.gates.length) (cap : Nat) (hcap : 3 ≤ cap)
    {l : Nat} (hl : l < R.gates.length) (hl_cap : varCard (varVecAt R.gates l) ≤ cap) :
    (expandLeftChild R.gates hs cap l).length ≤ 4 * R.gates.length ∧
    (∀ t ∈ expandLeftChild R.gates hs cap l,
      t.2.length ≤ 3 ∧
      varLe (fun i => (t.2.map fun f => factorVarVec (balVarsVec R.gates) f i).sum)
        (varVecAt R.gates l) ∧
      ∀ f ∈ t.2, match f with
        | .inl h => varCard (balVarsVec R.gates h) ≤ cap / 2
        | .inr _ => True) ∧
    (∀ (ev : Fin (R.gates.length + R.gates.length * R.gates.length) → MvPolynomial (Fin n) F),
      (∀ h, balRank R.gates h ≤ cap → ev h = targetGatePoly R.gates h) →
      ((expandLeftChild R.gates hs cap l).map fun term =>
        MvPolynomial.C term.1 * (term.2.map fun f =>
          match f with | .inl h => ev h | .inr j => MvPolynomial.X j).prod).sum =
        wirePolyRec R.gates l) := by
  by_cases hhalf : varCard (varVecAt R.gates l) ≤ cap / 2
  · have heq : expandLeftChild R.gates hs cap l =
        [((1 : F), [.inl (valIdx R.gates.length l hs)])] := by
      simp [expandLeftChild, hhalf]
    refine ⟨by rw [heq]; simp; omega, ?_, ?_⟩
    · intro t ht
      rw [heq, List.mem_singleton] at ht; subst ht
      refine ⟨by simp, fun i => ?_, fun f hf => ?_⟩
      · dsimp only
        rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, factorVarVec,
          balVarsVec_valIdx R.gates hs hl]
      · simp only [List.mem_singleton] at hf; subst hf
        dsimp only
        rw [balVarsVec_valIdx R.gates hs hl]
        exact hhalf
    · intro ev hev
      rw [heq]
      have hrk : balRank R.gates (valIdx R.gates.length l hs) ≤ cap := by
        unfold balRank; rw [balVarsVec_valIdx R.gates hs hl]; omega
      have hev1 := hev (valIdx R.gates.length l hs) hrk
      dsimp only [targetGatePoly] at hev1
      rw [decodeBalIdx_valIdx hs hl] at hev1
      dsimp only at hev1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
        List.prod_nil, mul_one, map_one, one_mul, add_zero]
      exact hev1
  · by_cases hle2 : varCard (varVecAt R.gates l) ≤ 2
    · have heq : expandLeftChild R.gates hs cap l =
          (expandLe2 (wirePolyRec R.gates l) (varVecAt R.gates l)).map
            fun t => (t.1, t.2.map Sum.inr) := by
        simp [expandLeftChild, hhalf, hle2]
      obtain ⟨hlen, _, hvars, hsum⟩ :=
        expandLe2_spec (wirePolyRec R.gates l) (varVecAt R.gates l) hle2
          (wirePolyRec_polyDegLeVec R.gates hWF.1 l hl)
      refine ⟨by rw [heq, List.length_map]; omega, ?_, ?_⟩
      · intro t ht
        rw [heq] at ht
        obtain ⟨s, hs_in, rfl⟩ := List.mem_map.mp ht
        obtain ⟨hslen, hsle⟩ := hvars s hs_in
        refine ⟨by simp; omega, fun i => ?_, fun f hf => ?_⟩
        · dsimp only
          rw [sum_map_varSingle_eq_count]
          exact hsle i
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
          trivial
      · intro ev _
        rw [heq, List.map_map]
        have hmap_eq : ((expandLe2 (wirePolyRec R.gates l) (varVecAt R.gates l)).map
            ((fun term : F × List (Fin (R.gates.length + R.gates.length * R.gates.length) ⊕ Fin n) =>
                MvPolynomial.C term.1 * (term.2.map fun f =>
                  match f with | .inl h => ev h | .inr j => MvPolynomial.X j).prod) ∘
              fun t => (t.1, t.2.map Sum.inr))).sum =
            ((expandLe2 (wirePolyRec R.gates l) (varVecAt R.gates l)).map fun t =>
              MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod).sum := by
          congr 1; refine List.map_congr_left fun s _ => ?_
          simp [Function.comp_def, List.map_map]
        rw [hmap_eq]
        exact hsum
    · have hl3 : 3 ≤ varCard (varVecAt R.gates l) := by omega
      have heq : expandLeftChild R.gates hs cap l = frontier42Terms R.gates hs l := by
        simp [expandLeftChild, hhalf, hle2]
      obtain ⟨hlen, hterm, heval⟩ := frontier42Terms_spec R hWF hRH hs hl hl3
      refine ⟨by rw [heq]; omega, ?_, ?_⟩
      · intro t ht
        rw [heq] at ht
        obtain ⟨htl, htv, htf⟩ := hterm t ht
        refine ⟨htl, htv, fun f hf => ?_⟩
        have h1 := htf f hf
        cases f with
        | inl h => exact h1.trans (Nat.div_le_div_right hl_cap)
        | inr _ => trivial
      · intro ev hev
        rw [heq]
        exact heval ev fun h hrk => hev h (hrk.trans hl_cap)

private theorem frontier43Terms_spec {F : Type} [CommSemiring F] {n : Nat}
    (R : ArithDAG F n) (hWF : R.WellFormed) (hRH : IsRightHeavy R)
    (hs : 1 ≤ R.gates.length) {u v : Nat} (hu : u < R.gates.length) (hv : v < R.gates.length)
    (huv3 : 3 ≤ varCard (quotVarVecAt R.gates u v)) :
    (frontier43Terms R.gates hs u v).length ≤
        4 * R.gates.length * R.gates.length + 2 * R.gates.length ∧
    (∀ term ∈ frontier43Terms R.gates hs u v,
      term.2.length ≤ 5 ∧
      varLe (fun i => (term.2.map fun f => factorVarVec (balVarsVec R.gates) f i).sum)
        (quotVarVecAt R.gates u v) ∧
      ∀ f ∈ term.2, match f with
        | .inl h => varCard (balVarsVec R.gates h) ≤ varCard (quotVarVecAt R.gates u v) / 2
        | .inr _ => True) ∧
    (∀ (ev : Fin (R.gates.length + R.gates.length * R.gates.length) → MvPolynomial (Fin n) F),
      (∀ h, balRank R.gates h ≤ varCard (quotVarVecAt R.gates u v) →
        ev h = targetGatePoly R.gates h) →
      ((frontier43Terms R.gates hs u v).map fun term =>
        MvPolynomial.C term.1 * (term.2.map fun f =>
          match f with | .inl h => ev h | .inr j => MvPolynomial.X j).prod).sum =
        gateQuot R.gates u v) := by
  have hm2 : 2 ≤ (varCard (quotVarVecAt R.gates u v) + 1) / 2 := by
    have : 3 ≤ varCard (quotVarVecAt R.gates u v) := huv3
    omega
  have hm1 : 1 ≤ (varCard (quotVarVecAt R.gates u v) + 1) / 2 := by omega
  have hmul_mem : ∀ w ∈ frontierQuotMul R.gates ((varCard (quotVarVecAt R.gates u v) + 1) / 2) u v,
      ∃ l r, w < R.gates.length ∧ l < R.gates.length ∧ r < R.gates.length ∧ w ≠ v ∧
        rightmostReachable R.gates u w = true ∧ rightmostReachable R.gates r v = true ∧
        portChild R.gates w .L = l ∧ portChild R.gates w .R = r ∧
        varCard (varVecAt R.gates l) ≤ varCard (quotVarVecAt R.gates u v) ∧
        varCard (quotVarVecAt R.gates u w) ≤ varCard (quotVarVecAt R.gates u v) / 2 ∧
        varCard (quotVarVecAt R.gates r v) ≤ varCard (quotVarVecAt R.gates u v) / 2 ∧
        varLe (varAdd (varAdd (quotVarVecAt R.gates u w) (varVecAt R.gates l))
          (quotVarVecAt R.gates r v)) (quotVarVecAt R.gates u v) := by
    intro w hw
    unfold frontierQuotMul at hw
    rw [List.mem_filter] at hw
    have hw_lt : w < R.gates.length := List.mem_range.mp hw.1
    have hhw := hw.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw
    rcases hhw with ⟨⟨⟨hreach_uw, hreach_wv⟩, hwv⟩, hmatch⟩
    split at hmatch
    · rename_i l r hgw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
      obtain ⟨hl_w, hr_w, hl_lt, hr_lt⟩ := arithDAG_gate_bounds_mul R.gates hWF.1 hw_lt hgw
      have hreach_rv : rightmostReachable R.gates r v = true := by
        rwa [rightmostReachable_mul_here R.gates hwv hgw hr_w] at hreach_wv
      have hqwv : quotVarVecAt R.gates w v =
          varAdd (varVecAt R.gates l) (quotVarVecAt R.gates r v) := by
        rw [quotVarVecAt_mul_here R.gates hwv hgw hl_w hr_w, hreach_rv]; rfl
      have hqwv_card : varCard (quotVarVecAt R.gates w v) =
          varCard (varVecAt R.gates l) + varCard (quotVarVecAt R.gates r v) := by
        rw [hqwv, varCard_add]
      have hobs := kos19_obs27_snipped R.gates hWF.1 hu hw_lt hreach_uw hreach_wv
      have hobs_c := varCard_le_of_varLe hobs
      rw [varCard_add, hqwv, varCard_add] at hobs_c
      refine ⟨l, r, hw_lt, hl_lt, hr_lt, hwv, hreach_uw, hreach_rv,
        by rw [portChild, hgw], by rw [portChild, hgw], ?_, ?_, ?_, fun i => ?_⟩
      · omega
      · omega
      · omega
      · have hi := hobs i
        rw [hqwv] at hi
        dsimp only [varAdd] at hi ⊢
        omega
    · simp at hmatch
  have hterm_prop :
      ∀ term ∈ frontier43Terms R.gates hs u v,
        term.2.length ≤ 5 ∧
        varLe (fun i => (term.2.map fun f => factorVarVec (balVarsVec R.gates) f i).sum)
          (quotVarVecAt R.gates u v) ∧
        ∀ f ∈ term.2, match f with
          | .inl h => varCard (balVarsVec R.gates h) ≤ varCard (quotVarVecAt R.gates u v) / 2
          | .inr _ => True := by
    intro term ht
    unfold frontier43Terms at ht
    rw [List.mem_append] at ht
    rcases ht with hm_mem | ha_mem
    · rw [List.mem_flatMap] at hm_mem
      obtain ⟨w, hw, ht_w⟩ := hm_mem
      obtain ⟨l, r, hw_lt, hl_lt, hr_lt, _, _, _, hL, hR, hl_cap, hquw_card, hqrv_card, hle_sum⟩ :=
        hmul_mem w hw
      obtain ⟨t, ht_in, rfl⟩ := List.mem_map.mp ht_w
      obtain ⟨_, hchild_prop, _⟩ :=
        expandLeftChild_spec R hWF hRH hs (varCard (quotVarVecAt R.gates u v)) huv3 hl_lt hl_cap
      rw [hL] at ht_in
      obtain ⟨ht_len, ht_var, ht_fac⟩ := hchild_prop t ht_in
      refine ⟨by simp; omega, fun i => ?_, fun f hf => ?_⟩
      · simp only [hR, List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, factorVarVec, balVarsVec_quotIdx R.gates hs hu hw_lt,
          balVarsVec_quotIdx R.gates hs hr_lt hv, add_zero]
        have hi1 := hle_sum i
        have hi2 := ht_var i
        dsimp only [factorVarVec] at hi2
        dsimp only [varAdd] at hi1
        omega
      · simp only [hR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with (rfl | hf_t) | rfl
        · simpa [balVarsVec_quotIdx R.gates hs hu hw_lt] using hquw_card
        · exact ht_fac f hf_t
        · simpa [balVarsVec_quotIdx R.gates hs hr_lt hv] using hqrv_card
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨hw_lt, hreach_uw, hreach_wv, hwv, l, r, hgw, hmw, _, hqcv, hlr⟩ :=
        mem_frontierQuotAdd_spec R.gates _ u v hp
      obtain ⟨hl_w, hr_w, hl_lt, hr_lt⟩ := arithDAG_gate_bounds_add R.gates hWF.1 hw_lt hgw
      have hqwv : quotVarVecAt R.gates p.1 v =
          varMax (quotVarVecAt R.gates l v) (quotVarVecAt R.gates r v) :=
        quotVarVecAt_add_here R.gates hwv hgw hl_w hr_w
      have hobs := kos19_obs27_snipped R.gates hWF.1 hu hw_lt hreach_uw hreach_wv
      have hobs_c := varCard_le_of_varLe hobs
      rw [varCard_add] at hobs_c
      have hquw_card : varCard (quotVarVecAt R.gates u p.1) ≤
          varCard (quotVarVecAt R.gates u v) / 2 := by omega
      have hc_lt : portChild R.gates p.1 p.2 < R.gates.length := by
        rcases hlr with hL | hR <;> [rw [hL]; rw [hR]] <;> assumption
      have hle_c : varLe (quotVarVecAt R.gates (portChild R.gates p.1 p.2) v)
          (quotVarVecAt R.gates p.1 v) := by
        intro i; rw [hqwv]
        rcases hlr with hL | hR
        · rw [hL]; exact le_max_left _ _
        · rw [hR]; exact le_max_right _ _
      have hc_card : varCard (quotVarVecAt R.gates (portChild R.gates p.1 p.2) v) ≤
          varCard (quotVarVecAt R.gates u v) / 2 := by omega
      refine ⟨by simp, fun i => ?_, fun f hf => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          factorVarVec, balVarsVec_quotIdx R.gates hs hu hw_lt,
          balVarsVec_quotIdx R.gates hs hc_lt hv, add_zero]
        have hi1 := hobs i
        have hi2 := hle_c i
        dsimp only [varAdd] at hi1
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · simpa [balVarsVec_quotIdx R.gates hs hu hw_lt] using hquw_card
        · simpa [balVarsVec_quotIdx R.gates hs hc_lt hv] using hc_card
  have hlen : (frontier43Terms R.gates hs u v).length ≤
      4 * R.gates.length * R.gates.length + 2 * R.gates.length := by
    unfold frontier43Terms
    rw [List.length_append, List.length_map]
    have hmul_len : ((frontierQuotMul R.gates ((varCard (quotVarVecAt R.gates u v) + 1) / 2) u v).flatMap
        fun w => (expandLeftChild R.gates hs (varCard (quotVarVecAt R.gates u v))
            (portChild R.gates w .L)).map fun t =>
          (t.1, [.inl (quotIdx R.gates.length u w hs)] ++ t.2 ++
            [.inl (quotIdx R.gates.length (portChild R.gates w .R) v hs)])).length ≤
        4 * R.gates.length * R.gates.length := by
      rw [List.length_flatMap]
      simp_rw [List.length_map]
      have hbound : ∀ k ∈ (frontierQuotMul R.gates
          ((varCard (quotVarVecAt R.gates u v) + 1) / 2) u v).map
          (fun w => (expandLeftChild R.gates hs (varCard (quotVarVecAt R.gates u v))
              (portChild R.gates w .L)).length),
          k ≤ 4 * R.gates.length := by
        intro k hk
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
        obtain ⟨l, _, _, hl_lt, _, _, _, _, hL, _, hl_cap, _, _, _⟩ := hmul_mem w hw
        rw [hL]
        exact (expandLeftChild_spec R hWF hRH hs _ huv3 hl_lt hl_cap).1
      have hf := List.sum_le_length_nsmul _ (4 * R.gates.length) hbound
      simp only [List.length_map, smul_eq_mul] at hf
      have hf2 := frontierQuotMul_length_le R.gates
        ((varCard (quotVarVecAt R.gates u v) + 1) / 2) u v
      have hf3 : (frontierQuotMul R.gates ((varCard (quotVarVecAt R.gates u v) + 1) / 2) u v).length *
          (4 * R.gates.length) ≤ R.gates.length * (4 * R.gates.length) :=
        Nat.mul_le_mul_right _ hf2
      have hf4 : R.gates.length * (4 * R.gates.length) = 4 * R.gates.length * R.gates.length := by
        ring
      exact hf.trans (hf3.trans (Nat.le_of_eq hf4))
    have hadd_len := frontierQuotAdd_length_le R.gates
      ((varCard (quotVarVecAt R.gates u v) + 1) / 2) u v
    omega
  refine ⟨hlen, hterm_prop, ?_⟩
  intro ev hev
  have hdecomp := kos19_lemma41_quot_decomp R.gates hWF.1 v hm1 u hu (by omega)
  rw [hdecomp]
  unfold frontier43Terms
  rw [List.map_append, List.sum_append]
  congr 1
  · have hflat :
        (((frontierQuotMul R.gates ((varCard (quotVarVecAt R.gates u v) + 1) / 2) u v).flatMap
            fun w => (expandLeftChild R.gates hs (varCard (quotVarVecAt R.gates u v))
                (portChild R.gates w .L)).map fun t =>
              (t.1, [.inl (quotIdx R.gates.length u w hs)] ++ t.2 ++
                [.inl (quotIdx R.gates.length (portChild R.gates w .R) v hs)])).map fun term =>
            MvPolynomial.C term.1 * (term.2.map fun f =>
              match f with | .inl h => ev h | .inr j => MvPolynomial.X j).prod).sum =
          ((frontierQuotMul R.gates ((varCard (quotVarVecAt R.gates u v) + 1) / 2) u v).map fun w =>
            gateQuot R.gates u w * wirePolyRec R.gates (portChild R.gates w .L) *
              gateQuot R.gates (portChild R.gates w .R) v).sum := by
      have hfm : ∀ (xs : List Nat)
          (F1 : Nat → List (F × List (Fin (R.gates.length + R.gates.length * R.gates.length) ⊕ Fin n)))
          (G1 : Nat → MvPolynomial (Fin n) F),
          (∀ w ∈ xs, ((F1 w).map fun term => MvPolynomial.C term.1 * (term.2.map fun f =>
            match f with | .inl h => ev h | .inr j => MvPolynomial.X j).prod).sum = G1 w) →
          ((xs.flatMap F1).map fun term => MvPolynomial.C term.1 * (term.2.map fun f =>
            match f with | .inl h => ev h | .inr j => MvPolynomial.X j).prod).sum =
            (xs.map G1).sum := by
        intro xs F1 G1 hfg
        induction xs with
        | nil => simp
        | cons x tl ih =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons, hfg x List.mem_cons_self, ih fun y hy => hfg y (List.mem_cons_of_mem _ hy)]
      refine hfm _ _ _ fun w hw => ?_
      obtain ⟨l, r, hw_lt, hl_lt, hr_lt, _, _, _, hL, hR, hl_cap, hquw_card, hqrv_card, _⟩ :=
        hmul_mem w hw
      have hquw_ev : ev (quotIdx R.gates.length u w hs) = gateQuot R.gates u w := by
        have hrk : balRank R.gates (quotIdx R.gates.length u w hs) ≤
            varCard (quotVarVecAt R.gates u v) := by
          unfold balRank; rw [balVarsVec_quotIdx R.gates hs hu hw_lt]; omega
        have he1 := hev _ hrk
        dsimp only [targetGatePoly] at he1
        rw [decodeBalIdx_quotIdx hs hu hw_lt] at he1
        exact he1
      have hqrv_ev : ev (quotIdx R.gates.length r v hs) = gateQuot R.gates r v := by
        have hrk : balRank R.gates (quotIdx R.gates.length r v hs) ≤
            varCard (quotVarVecAt R.gates u v) := by
          unfold balRank; rw [balVarsVec_quotIdx R.gates hs hr_lt hv]; omega
        have he2 := hev _ hrk
        dsimp only [targetGatePoly] at he2
        rw [decodeBalIdx_quotIdx hs hr_lt hv] at he2
        exact he2
      have hl_ev := (expandLeftChild_spec R hWF hRH hs _ huv3 hl_lt hl_cap).2.2 ev hev
      rw [hL, hR, List.map_map]
      have hterm_eq :
          ((expandLeftChild R.gates hs (varCard (quotVarVecAt R.gates u v)) l).map
            ((fun term : F × List (Fin (R.gates.length + R.gates.length * R.gates.length) ⊕ Fin n) =>
                MvPolynomial.C term.1 * (term.2.map fun f =>
                  match f with | .inl h => ev h | .inr j => MvPolynomial.X j).prod) ∘
              fun t => (t.1, [.inl (quotIdx R.gates.length u w hs)] ++ t.2 ++
                [.inl (quotIdx R.gates.length r v hs)]))).sum =
            gateQuot R.gates u w *
              ((expandLeftChild R.gates hs (varCard (quotVarVecAt R.gates u v)) l).map fun term =>
                MvPolynomial.C term.1 * (term.2.map fun f =>
                  match f with | .inl h => ev h | .inr j => MvPolynomial.X j).prod).sum *
              gateQuot R.gates r v := by
        induction (expandLeftChild R.gates hs (varCard (quotVarVecAt R.gates u v)) l) with
        | nil => simp
        | cons t tl ih =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, Function.comp_apply,
              List.map_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
              hquw_ev, hqrv_ev] at ih ⊢
            rw [ih]
            ring
      rw [hterm_eq, hl_ev]
    exact hflat
  · rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have hmem : ((1 : F),
        [.inl (quotIdx R.gates.length u p.1 hs),
         .inl (quotIdx R.gates.length (portChild R.gates p.1 p.2) v hs)]) ∈
        frontier43Terms R.gates hs u v := by
      unfold frontier43Terms
      exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have htp := (hterm_prop _ hmem).2.2
    obtain ⟨hw_lt, _, _, _, l, r, hgw, _, _, _, hlr⟩ := mem_frontierQuotAdd_spec R.gates _ u v hp
    obtain ⟨_, _, hl_lt, hr_lt⟩ := arithDAG_gate_bounds_add R.gates hWF.1 hw_lt hgw
    have hc_lt : portChild R.gates p.1 p.2 < R.gates.length := by
      rcases hlr with hL | hR <;> [rw [hL]; rw [hR]] <;> assumption
    have heq1 : ev (quotIdx R.gates.length u p.1 hs) = gateQuot R.gates u p.1 := by
      have hc := htp (.inl (quotIdx R.gates.length u p.1 hs)) (by simp)
      have hrk : balRank R.gates (quotIdx R.gates.length u p.1 hs) ≤
          varCard (quotVarVecAt R.gates u v) := by
        unfold balRank; omega
      have he1 := hev _ hrk
      dsimp only [targetGatePoly] at he1
      rw [decodeBalIdx_quotIdx hs hu hw_lt] at he1
      exact he1
    have heq2 : ev (quotIdx R.gates.length (portChild R.gates p.1 p.2) v hs) =
        gateQuot R.gates (portChild R.gates p.1 p.2) v := by
      have hc := htp (.inl (quotIdx R.gates.length (portChild R.gates p.1 p.2) v hs)) (by simp)
      have hrk : balRank R.gates (quotIdx R.gates.length (portChild R.gates p.1 p.2) v hs) ≤
          varCard (quotVarVecAt R.gates u v) := by
        unfold balRank; omega
      have he2 := hev _ hrk
      dsimp only [targetGatePoly] at he2
      rw [decodeBalIdx_quotIdx hs hc_lt hv] at he2
      exact he2
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, map_one, one_mul, heq1, heq2]

/-- Compile a well-formed right-heavy binary `ArithDAG F n` into a balanced
`BalancedSumProdDAG F n` (`Theorem 5.1`, `[KOS19-E1, E5, E6]`). -/
noncomputable def kos19BalanceRightHeavy {F : Type} [CommSemiring F] {n : Nat}
    (R : ArithDAG F n) (hWF : R.WellFormed) (hRH : IsRightHeavy R) :
    BalancedSumProdDAG F n where
  numGates := R.gates.length + R.gates.length * R.gates.length
  gates g :=
    have hs : 1 ≤ R.gates.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hWF.2
    let v := balVarsVec R.gates g
    if varCard v ≤ 2 then
      (expandLe2 (targetGatePoly R.gates g) v).map fun t => (t.1, t.2.map Sum.inr)
    else
      match decodeBalIdx R.gates.length g with
      | .inl u => frontier42Terms R.gates hs u
      | .inr (u, w) => frontier43Terms R.gates hs u w
  output := valIdx R.gates.length R.output (Nat.lt_of_le_of_lt (Nat.zero_le _) hWF.2)
  varsVec := balVarsVec R.gates
  rank := balRank R.gates
  sumFaninBound := 4 * R.gates.length * R.gates.length + 2 * R.gates.length
  valid g := by
    have hs : 1 ≤ R.gates.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hWF.2
    dsimp only
    by_cases hle2 : varCard (balVarsVec R.gates g) ≤ 2
    · simp only [hle2, ↓reduceIte]
      have hpoly : PolyDegLeVec (targetGatePoly R.gates g) (balVarsVec R.gates g) := by
        rcases decodeBalIdx_spec hs g with ⟨u, hu, _, hdec⟩ | ⟨u, hu, v, hv, _, hdec⟩
        · simp only [targetGatePoly, balVarsVec, hdec]
          exact wirePolyRec_polyDegLeVec R.gates hWF.1 u hu
        · simp only [targetGatePoly, balVarsVec, hdec]
          exact gateQuot_polyDegLeVec R.gates hWF.1 v u hu
      obtain ⟨hlen4, hlen1, hvars, _⟩ :=
        expandLe2_spec (targetGatePoly R.gates g) (balVarsVec R.gates g) hle2 hpoly
      refine ⟨by rw [List.length_map]; nlinarith, by simp [balRank], fun term ht => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      obtain ⟨helen, hevar⟩ := hvars e he
      refine ⟨by dsimp only; rw [List.length_map]; omega, fun i => ?_, fun h1 => ?_, fun f hf => ?_⟩
      · dsimp only
        rw [sum_map_varSingle_eq_count]; exact hevar i
      · dsimp only
        rw [List.length_map]
        omega
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; trivial
    · simp only [hle2, ↓reduceIte]
      have hg3 : 3 ≤ varCard (balVarsVec R.gates g) := by omega
      rcases decodeBalIdx_spec hs g with ⟨u, hu, _, hdec⟩ | ⟨u, hu, v, hv, _, hdec⟩
      · simp only [hdec]
        have hu3 : 3 ≤ varCard (varVecAt R.gates u) := by
          simpa [balVarsVec, hdec] using hg3
        obtain ⟨hlen, hterm, _⟩ := frontier42Terms_spec R hWF hRH hs hu hu3
        have hle_sq : R.gates.length ≤ R.gates.length * R.gates.length := Nat.le_mul_self _
        have hring : 4 * R.gates.length * R.gates.length =
            4 * (R.gates.length * R.gates.length) := by ring
        refine ⟨by omega, by simp [balRank], fun term ht => ?_⟩
        obtain ⟨htl, htv, htf⟩ := hterm term ht
        refine ⟨by omega, fun i => by simpa [balVarsVec, hdec] using htv i, fun h1 => ?_, fun f hf => ?_⟩
        · omega
        · have hf1 := htf f hf
          cases f with
          | inl h =>
              have hcard : varCard (balVarsVec R.gates h) ≤ varCard (balVarsVec R.gates g) / 2 := by
                simpa [balVarsVec, hdec] using hf1
              refine ⟨?_, fun _ => hcard⟩
              unfold balRank; omega
          | inr _ => trivial
      · simp only [hdec]
        have huv3 : 3 ≤ varCard (quotVarVecAt R.gates u v) := by
          simpa [balVarsVec, hdec] using hg3
        obtain ⟨hlen, hterm, _⟩ := frontier43Terms_spec R hWF hRH hs hu hv huv3
        refine ⟨hlen, by simp [balRank], fun term ht => ?_⟩
        obtain ⟨htl, htv, htf⟩ := hterm term ht
        refine ⟨htl, fun i => by simpa [balVarsVec, hdec] using htv i, fun h1 => ?_, fun f hf => ?_⟩
        · omega
        · have hf1 := htf f hf
          cases f with
          | inl h =>
              have hcard : varCard (balVarsVec R.gates h) ≤ varCard (balVarsVec R.gates g) / 2 := by
                simpa [balVarsVec, hdec] using hf1
              refine ⟨?_, fun _ => hcard⟩
              unfold balRank; omega
          | inr _ => trivial

/-- Specification of `kos19BalanceRightHeavy`: preserves `toMvPoly`, multi-`k`-icity, and
zero `n`-overhead gate and fan-in bounds. -/
theorem kos19BalanceRightHeavy_spec {F : Type} [CommSemiring F] {n : Nat}
    (R : ArithDAG F n) (hWF : R.WellFormed) (hRH : IsRightHeavy R) :
    let B := kos19BalanceRightHeavy R hWF hRH
    B.numGates = R.size + R.size * R.size ∧
    B.sumFaninBound = 4 * R.size * R.size + 2 * R.size ∧
    B.toMvPoly = R.toMvPoly ∧
    (∀ k : Nat, ArithDAGIsMultiKic R k → B.IsMultiKic k) := by
  let B := kos19BalanceRightHeavy R hWF hRH
  have hs : 1 ≤ R.gates.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hWF.2
  have hev_all : ∀ r (g : Fin B.numGates), B.rank g ≤ r →
      B.evalGate g = targetGatePoly R.gates g := by
    intro r
    induction r with
    | zero =>
        intro g hg
        have h1 := (B.valid g).2.1
        omega
    | succ r ih =>
        intro g hg
        rw [B.evalGate_eq]
        have hev_ih : ∀ h, balRank R.gates h ≤ r → B.evalGate h = targetGatePoly R.gates h :=
          fun h hrk => ih h hrk
        change ((B.gates g).map fun term =>
            MvPolynomial.C term.1 * (term.2.map fun f =>
              match f with | .inl h => B.evalGate h | .inr j => MvPolynomial.X j).prod).sum = _
        by_cases hle2 : varCard (balVarsVec R.gates g) ≤ 2
        · have hgate : B.gates g =
              (expandLe2 (targetGatePoly R.gates g) (balVarsVec R.gates g)).map fun t =>
                (t.1, t.2.map Sum.inr) := by
            simp [B, kos19BalanceRightHeavy, hle2]
          have hpoly : PolyDegLeVec (targetGatePoly R.gates g) (balVarsVec R.gates g) := by
            rcases decodeBalIdx_spec hs g with ⟨u, hu, _, hdec⟩ | ⟨u, hu, v, hv, _, hdec⟩
            · simp only [targetGatePoly, balVarsVec, hdec]
              exact wirePolyRec_polyDegLeVec R.gates hWF.1 u hu
            · simp only [targetGatePoly, balVarsVec, hdec]
              exact gateQuot_polyDegLeVec R.gates hWF.1 v u hu
          obtain ⟨_, _, _, hsum⟩ :=
            expandLe2_spec (targetGatePoly R.gates g) (balVarsVec R.gates g) hle2 hpoly
          rw [hgate, List.map_map]
          have hmap_eq : ((expandLe2 (targetGatePoly R.gates g) (balVarsVec R.gates g)).map
              ((fun term => MvPolynomial.C term.1 * (term.2.map fun f =>
                  match f with | .inl h => B.evalGate h | .inr j => MvPolynomial.X j).prod) ∘
                fun t => (t.1, t.2.map Sum.inr))).sum =
              ((expandLe2 (targetGatePoly R.gates g) (balVarsVec R.gates g)).map fun t =>
                MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod).sum := by
            congr 1; refine List.map_congr_left fun t _ => ?_
            simp [Function.comp_def, List.map_map]
          rw [hmap_eq]
          exact hsum
        · have hg3 : 3 ≤ varCard (balVarsVec R.gates g) := by omega
          have hr_eq : varCard (balVarsVec R.gates g) ≤ r := by
            change balRank R.gates g ≤ r + 1 at hg
            unfold balRank at hg; omega
          rcases decodeBalIdx_spec hs g with ⟨u, hu, _, hdec⟩ | ⟨u, hu, v, hv, _, hdec⟩
          · have hgate : B.gates g = frontier42Terms R.gates hs u := by
              simp [B, kos19BalanceRightHeavy, hle2, hdec]
            have hu3 : 3 ≤ varCard (varVecAt R.gates u) := by
              simpa [balVarsVec, hdec] using hg3
            obtain ⟨_, _, heval⟩ := frontier42Terms_spec R hWF hRH hs hu hu3
            rw [hgate]
            have hev_fn : ∀ h, balRank R.gates h ≤ varCard (varVecAt R.gates u) →
                B.evalGate h = targetGatePoly R.gates h := fun h hrk =>
              hev_ih h (hrk.trans (by simpa [balVarsVec, hdec] using hr_eq))
            have hgoal := heval B.evalGate hev_fn
            dsimp only [targetGatePoly]
            rw [hdec]
            dsimp only
            refine Eq.trans ?_ hgoal
            congr 1
            refine List.map_congr_left fun term _ => ?_
            congr 2
            refine List.map_congr_left fun f _ => ?_
            cases f <;> rfl
          · have hgate : B.gates g = frontier43Terms R.gates hs u v := by
              simp [B, kos19BalanceRightHeavy, hle2, hdec]
            have huv3 : 3 ≤ varCard (quotVarVecAt R.gates u v) := by
              simpa [balVarsVec, hdec] using hg3
            obtain ⟨_, _, heval⟩ := frontier43Terms_spec R hWF hRH hs hu hv huv3
            rw [hgate]
            have hev_fn : ∀ h, balRank R.gates h ≤ varCard (quotVarVecAt R.gates u v) →
                B.evalGate h = targetGatePoly R.gates h := fun h hrk =>
              hev_ih h (hrk.trans (by simpa [balVarsVec, hdec] using hr_eq))
            have hgoal := heval B.evalGate hev_fn
            dsimp only [targetGatePoly]
            rw [hdec]
            dsimp only
            refine Eq.trans ?_ hgoal
            congr 1
            refine List.map_congr_left fun term _ => ?_
            congr 2
            refine List.map_congr_left fun f _ => ?_
            cases f <;> rfl
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have h1 := hev_all (B.rank B.output) B.output (Nat.le_refl _)
    change B.evalGate B.output = targetGatePoly R.gates B.output at h1
    have h2 : targetGatePoly R.gates B.output = wirePolyRec R.gates R.output := by
      simp [B, kos19BalanceRightHeavy, targetGatePoly, decodeBalIdx_valIdx hs hWF.2]
    rw [BalancedSumProdDAG.toMvPoly, h1, h2, wirePolyRec_eq_evalWires R.gates hWF.1 R.output hWF.2]
    rfl
  · intro k ⟨_, hmk⟩ g i
    have hvar_u : ∀ u < R.gates.length, IsMultiKicVec k (varVecAt R.gates u) := by
      intro u hu
      rw [varVecAt_eq_arithDAGVarWires R.gates hWF.1 u hu]
      have hlen_vs : (arithDAGVarWires R.gates).length = R.gates.length :=
        arithDAGVarWires_length R.gates
      have hmem : (arithDAGVarWires R.gates).getD u (fun _ => 0) ∈ arithDAGVarWires R.gates := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem _
      exact hmk _ hmem
    rcases decodeBalIdx_spec hs g with ⟨u, hu, _, hdec⟩ | ⟨u, hu, v, hv, _, hdec⟩
    · simp only [kos19BalanceRightHeavy, balVarsVec, hdec]
      exact hvar_u u hu i
    · simp only [kos19BalanceRightHeavy, balVarsVec, hdec]
      exact (quotVarVec_le_varVec R.gates hWF.1 hu hv i).trans (hvar_u u hu i)

/-- **Full `Theorem 5.1` Compiler (`kos19BalanceDAG`):** compiles any well-formed unbounded-fan-in
`UnboundedDAG F n` (`size := wireSize`) via binarization (`[KOS19-E2]`), right-heavy orientation
(`[KOS19-E6]`), and frontier balancing (`[KOS19-E1, E5]`) into a balanced sum-of-≤5-products
`BalancedSumProdDAG F n` of gate count `O(wireSize^2)`. -/
noncomputable def kos19BalanceDAG {F : Type} [CommSemiring F] {n : Nat}
    (C : UnboundedDAG F n) (hWF : C.WellFormed) : BalancedSumProdDAG F n :=
  let B0 := binarizeUnboundedDAG C
  let R := orientRightHeavy B0
  have hB0 := (binarizeUnboundedDAG_spec C hWF).1
  have hR := orientRightHeavy_spec B0 hB0
  kos19BalanceRightHeavy R hR.1 hR.2.2.2.2

/-- **`KOS '19` Theorem 5.1 (`kos19_theorem51_balance`, `[KOS19-E1, E2, E5, E6]`):**
Every well-formed syntactically multi-`k`-ic unbounded-fan-in arithmetic DAG `C : UnboundedDAG F n`
with `wireSize = s` compiles to an equivalent balanced `BalancedSumProdDAG F n` (`B`) and
binary `ArithDAG F n` (`D`) with polynomial size completely independent of `n`, `IsMultiKic k`,
and factor halving `|Var(h)| ≤ |Var(g)| / 2` across all `≤ 5`-factor product gates. -/
theorem kos19_theorem51_balance {F : Type} [CommSemiring F] {n : Nat}
    (C : UnboundedDAG F n) (hWF : C.WellFormed) :
    let B := kos19BalanceDAG C hWF
    let D := BalancedSumProdDAG.balancedSumProdToArithDAG B
    B.numGates ≤ 2 * C.wireSize + 4 * C.wireSize ^ 2 ∧
    B.sumFaninBound ≤ 16 * C.wireSize ^ 2 + 4 * C.wireSize ∧
    B.toMvPoly = C.toMvPoly ∧
    (∀ k : Nat, C.IsMultiKic k → B.IsMultiKic k) ∧
    D.WellFormed ∧
    D.size ≤ (2 * C.wireSize + 4 * C.wireSize ^ 2) *
      (1 + 12 * (16 * C.wireSize ^ 2 + 4 * C.wireSize)) ∧
    D.toMvPoly = C.toMvPoly ∧
    (∀ k : Nat, C.IsMultiKic k → ArithDAGIsMultiKic D k) := by
  let B0 := binarizeUnboundedDAG C
  obtain ⟨hB0_wf, hB0_sz, hB0_pol, _, hB0_mk⟩ := binarizeUnboundedDAG_spec C hWF
  let R := orientRightHeavy B0
  obtain ⟨hR_wf, hR_sz, hR_var, hR_pol, hR_rh⟩ := orientRightHeavy_spec B0 hB0_wf
  let B := kos19BalanceRightHeavy R hR_wf hR_rh
  obtain ⟨hB_ng, hB_fb, hB_pol, hB_mk⟩ := kos19BalanceRightHeavy_spec R hR_wf hR_rh
  have hRs_le : R.size ≤ 2 * C.wireSize := by
    change (orientRightHeavy (binarizeUnboundedDAG C)).size ≤ 2 * C.wireSize
    rw [hR_sz]; exact hB0_sz
  have hB_ng_le : B.numGates ≤ 2 * C.wireSize + 4 * C.wireSize ^ 2 := by
    rw [hB_ng]
    have hsq : R.size * R.size ≤ (2 * C.wireSize) * (2 * C.wireSize) :=
      Nat.mul_le_mul hRs_le hRs_le
    have hring : (2 * C.wireSize) * (2 * C.wireSize) = 4 * C.wireSize ^ 2 := by ring
    omega
  have hB_fb_le : B.sumFaninBound ≤ 16 * C.wireSize ^ 2 + 4 * C.wireSize := by
    rw [hB_fb]
    have hsq : R.size * R.size ≤ (2 * C.wireSize) * (2 * C.wireSize) :=
      Nat.mul_le_mul hRs_le hRs_le
    have hring1 : 4 * R.size * R.size = 4 * (R.size * R.size) := by ring
    have hring2 : 4 * ((2 * C.wireSize) * (2 * C.wireSize)) = 16 * C.wireSize ^ 2 := by ring
    have hmul : 4 * (R.size * R.size) ≤ 4 * ((2 * C.wireSize) * (2 * C.wireSize)) :=
      Nat.mul_le_mul_left 4 hsq
    omega
  have hB_pol_eq : B.toMvPoly = C.toMvPoly := hB_pol.trans (hR_pol.trans hB0_pol)
  have hB_mk_fn : ∀ k : Nat, C.IsMultiKic k → B.IsMultiKic k := by
    intro k hk
    have hmk0 := hB0_mk k hk
    have hmkR : ArithDAGIsMultiKic R k := by
      refine ⟨hR_wf, ?_⟩
      simpa [R, hR_var] using hmk0.2
    exact hB_mk k hmkR
  refine ⟨hB_ng_le, hB_fb_le, hB_pol_eq, hB_mk_fn, ?_⟩
  have hkmax : B.IsMultiKic ((List.finRange B.numGates).foldr
      (fun g m => max m ((List.finRange n).foldr (fun i a => max a (B.varsVec g i)) 0)) 0) := by
    intro g i
    have hmem_g : g ∈ List.finRange B.numGates := List.mem_finRange g
    have hmax_row : ∀ (xs : List (Fin n)) (a : Fin n → Nat) (j : Fin n),
        j ∈ xs → a j ≤ xs.foldr (fun x acc => max acc (a x)) 0 := by
      intro xs a j hj
      induction xs with
      | nil => simp at hj
      | cons x tl ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hj with rfl | htl
          · exact le_max_right _ _
          · exact (ih htl).trans (le_max_left _ _)
    have hmax_col : ∀ (gs : List (Fin B.numGates)) (f : Fin B.numGates → Nat) (u : Fin B.numGates),
        u ∈ gs → f u ≤ gs.foldr (fun g' acc => max acc (f g')) 0 := by
      intro gs f u hu
      induction gs with
      | nil => simp at hu
      | cons x tl ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hu with rfl | htl
          · exact le_max_right _ _
          · exact (ih htl).trans (le_max_left _ _)
    let rowMax (g' : Fin B.numGates) : Nat :=
      (List.finRange n).foldr (fun i a => max a (B.varsVec g' i)) 0
    have h1 : B.varsVec g i ≤ rowMax g := hmax_row (List.finRange n) (B.varsVec g) i (List.mem_finRange i)
    exact h1.trans (hmax_col (List.finRange B.numGates) rowMax g hmem_g)
  obtain ⟨hD_wf, hD_sz, hD_pol, _⟩ := BalancedSumProdDAG.balancedSumProdToArithDAG_spec B _ hkmax
  refine ⟨hD_wf, ?_, hD_pol.trans hB_pol_eq, ?_⟩
  · refine hD_sz.trans (Nat.mul_le_mul hB_ng_le (by omega))
  · intro k hk
    exact (BalancedSumProdDAG.balancedSumProdToArithDAG_spec B k (hB_mk_fn k hk)).2.2.2

/-- Output syntactic variable vector `(kos19BalanceDAG C hWF).varsVec (kos19BalanceDAG C hWF).output`
equals `(UnboundedDAG.varWires C.gates).getD C.output (fun _ => 0)`. -/
theorem kos19BalanceDAG_output_varsVec {F : Type} [CommSemiring F] {n : Nat}
    (C : UnboundedDAG F n) (hWF : C.WellFormed) :
    (kos19BalanceDAG C hWF).varsVec (kos19BalanceDAG C hWF).output =
      (UnboundedDAG.varWires C.gates).getD C.output (fun _ => 0) := by
  let B0 := binarizeUnboundedDAG C
  have hB0 := binarizeUnboundedDAG_spec C hWF
  let R := orientRightHeavy B0
  have hR := orientRightHeavy_spec B0 hB0.1
  have hs : 1 ≤ R.gates.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hR.1.2
  have h1 : (kos19BalanceDAG C hWF).varsVec (kos19BalanceDAG C hWF).output =
      varVecAt R.gates R.output := by
    change balVarsVec R.gates (valIdx R.gates.length R.output hs) = varVecAt R.gates R.output
    exact balVarsVec_valIdx R.gates hs hR.1.2
  have h2 : varVecAt R.gates R.output = arithDAGVar R R.output :=
    varVecAt_eq_arithDAGVarWires R.gates hR.1.1 R.output hR.1.2
  have h3 : arithDAGVar R R.output = arithDAGVar B0 B0.output := by
    change (arithDAGVarWires R.gates).getD R.output (fun _ => 0) =
      (arithDAGVarWires B0.gates).getD B0.output (fun _ => 0)
    rw [hR.2.2.1]; rfl
  rw [h1, h2, h3]
  exact hB0.2.2.2.1

/-! ## Section 4: Kernel-Checked Witness for `[KOS19-E1]` Left-Child Expansion -/

/-- **`[KOS19-E1]` Kernel-Checked Witness (All Three Branches of `expandLeftChild`):**
demonstrates on `x0 * x1` (`|Var| = 2`) and `x0 * x1 * x2` (`|Var| = 3`) why naive left-child
retention (`[w_L]` unexpanded when `|Var(w_L)| > t / 2`) violates variable halving, whereas
repaired `expandLeftChild` keeps `[w_L]` at `t = 4` (`2 ≤ 4/2`), switches to constant-fan-in
`expandLe2` at `t = 3` (`2 > 3/2`), and expands via `(4.2)` at `t = 5` (`3 > 5/2`). -/
theorem kos19_erratum_e1_left_child_witness :
    let gs : List (ArithGate ℚ 6) :=
      [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5,
       .mul 0 1, .mul 6 2]
    have hs : 1 ≤ gs.length := by decide
    -- Branch 1 (`t = 4`, `|Var(6)| = 2 ≤ 4 / 2`): kept unexpanded as 1 factor `[6]`
    (expandLeftChild gs hs 4 6 = [((1 : ℚ), [.inl (valIdx gs.length 6 hs)])]) ∧
    -- Branch 2 (`t = 3`, `|Var(6)| = 2 > 3 / 2`): unexpanded `[6]` violates halving,
    -- while `expandLeftChild` uses `expandLe2` emitting exclusively degree-1 `.inr` factors (`≤ t / 2`)
    (¬ varCard (varVecAt gs 6) ≤ 3 / 2 ∧
      ∀ term ∈ expandLeftChild gs hs 3 6,
        term.2.length ≤ 2 ∧ ∀ f ∈ term.2, match f with | .inl _ => False | .inr _ => True) ∧
    -- Branch 3 (`t = 5`, `|Var(7)| = 3 > 5 / 2`): unexpanded `[7]` violates halving,
    -- while `expandLeftChild` calls `(4.2)` (`frontier42Terms gs hs 7`)
    (¬ varCard (varVecAt gs 7) ≤ 5 / 2 ∧
      expandLeftChild gs hs 5 7 = frontier42Terms gs hs 7) := by
  intro gs hs
  have hwf_val : ArithDAG.gatesValidFrom 0 gs = true := by decide
  have hv0 : varVecAt gs 0 = varSingle (0 : Fin 6) := by rw [varVecAt]; rfl
  have hv1 : varVecAt gs 1 = varSingle (1 : Fin 6) := by rw [varVecAt]; rfl
  have hv2 : varVecAt gs 2 = varSingle (2 : Fin 6) := by rw [varVecAt]; rfl
  have hv6 : varVecAt gs 6 = varAdd (varSingle (0 : Fin 6)) (varSingle (1 : Fin 6)) := by
    rw [varVecAt_mul_here gs (l := 0) (r := 1) rfl (by decide) (by decide), hv0, hv1]
  have hv7 : varVecAt gs 7 = varAdd (varVecAt gs 6) (varSingle (2 : Fin 6)) := by
    rw [varVecAt_mul_here gs (l := 6) (r := 2) rfl (by decide) (by decide), hv2]
  have hvc6 : varCard (varVecAt gs 6) = 2 := by
    rw [hv6, varCard_add, varCard_single, varCard_single]
  have hvc7 : varCard (varVecAt gs 7) = 3 := by
    rw [hv7, varCard_add, hvc6, varCard_single]
  refine ⟨?_, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · simp [expandLeftChild, hvc6]
  · intro term ht
    have hbranch : expandLeftChild gs hs 3 6 =
        (expandLe2 (wirePolyRec gs 6) (varVecAt gs 6)).map fun t => (t.1, t.2.map Sum.inr) := by
      simp [expandLeftChild, hvc6]
    rw [hbranch] at ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    obtain ⟨_, _, hvars, _⟩ :=
      expandLe2_spec (wirePolyRec gs 6) (varVecAt gs 6) (by omega)
        (wirePolyRec_polyDegLeVec gs hwf_val 6 (by decide))
    have h1 := (hvars e he).1
    refine ⟨by dsimp only; simp only [List.length_map]; omega, fun f hf => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
    trivial
  · simp [expandLeftChild, hvc7]

end PNP.KOS19RightHeavyMultiKicBalanceCore
