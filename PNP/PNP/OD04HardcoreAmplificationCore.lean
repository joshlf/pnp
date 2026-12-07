/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OD04NoiseStabilityCore
import PNP.ImpagliazzoHardcoreCore
import PNP.YaoXORAndImpagliazzoHardcore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# O'Donnell's Generic Direct-Product Amplification Lemma and Noise-Stability Bound

This module bridges `PNP.OD04NoiseStabilityCore` directly to `PNP.ImpagliazzoHardcoreCore` and
`PNP.YaoXORAndImpagliazzoHardcore` to formalize Ryan O'Donnell's generic direct-product hardness
amplification framework (*JCSS* 69(1):68–94, 2004, Theorem 4 / Lemma 11; *STOC* 2002):

1. **Exact `allVecs` / `allTuples` Bridges and Single-Block Circuit Restriction (Section 1):**
   - Bridges the duplicate-free list enumerations `allVecs n`, `allTuples k n`, `sumVecsQ`,
     `countVecs`, and `countTuples` of `PNP.ImpagliazzoHardcoreCore` to finite `Fintype` sums
     in `ℝ`.
   - Constructs constant `B2Circuit`s (`constB2Circuit`, size `0`) and single-block advice
     fixing `fixOtherBlocksB2 C j xs` (`fixSuffixB2 (fixPrefixB2 C prefix) suffix`), proving
     well-formedness, `varCount = n`, **zero gate overhead** (`size ≤ C.size`), and exact
     evaluation `evalB2Vec (fixOtherBlocksB2 C j xs) y = evalB2Vec C (concatVecs (update xs j y))`.

2. **Real-Valued Hardcore Measure Interface and Bridges to Impagliazzo's Lemma (Section 2):**
   - Defines `IsRealHardcoreMeasure f μ s p ε` (exact density `uniformExpect μ = p ∈ (0, 1]`
     and two-sided `(s, ε)`-unpredictability against `B2Circuit`s of size `≤ s`).
   - Proves exact scaling bridges from:
     * any `ImpagliazzoHardcoreCore.IsDenseMeasure` + `IsHardcoreMeasure`
       (`realHardcoreMeasure_of_impagliazzo`),
     * any `ImpagliazzoHardcoreCore.IsHardcoreSet` (`realHardcoreMeasure_of_hardcoreSet`), and
     * any explicit `p`-dense `(s, ε)`-hardcore subset `H` (`IsExplicitHardcoreSet`,
       including `2δ`-dense hardcore sets via `realHardcoreMeasure_of_explicitHardcoreSet`).

3. **Generic Direct-Product Amplification and Noise-Stability Corollary (Section 3):**
   - Defines `directProdComp g f xs := g (fun i => f (xs i))` and `funcBias f := |𝔼[f_±]| / 2`.
   - Proves **O'Donnell's Generic Direct-Product Amplification Lemma**
     (`od04_direct_product_amplification`) via the exact coordinate splitting `1 = μ(x) + (1 - μ(x))`
     and a `k`-step hybrid argument over hardcore coordinates with zero gate overhead and zero
     division by `1 - p`:
     for ANY combining function `g : (Fin k → Bool) → Bool`, ANY function `f` admitting a
     `p`-dense `(s, ε)`-hardcore measure `μ`, and ANY well-formed `(k * n)`-input `B2Circuit` `C`
     of size `≤ s`:
     `Pr_xs[C(xs) = g(f^k(xs))] ≤ 1/2 + (1/2) ExpBias_p(g) + (3/2) k p ε + (1/2) k funcBias(f)`.
   - Deduces the **Noise-Stability Amplification Theorem** (`od04_noise_stab_amplification`):
     `Pr_xs[C(xs) = g(f^k(xs))] ≤ 1/2 + (1/2) √(NoiseStab_{1 - p}(g)) + (3/2) k p ε + (1/2) k funcBias(f)`.
   - Plugs directly into `ImpagliazzoHardcoreCore.impagliazzo_hardcore_measure_exists` and
     `impagliazzo_hardcore_set_exists` (`od04_amplification_from_mild_hardness`,
     `od04_amplification_from_hardcore_set`) and specializes to `PARITY_k` to recover Yao's XOR
     exponent `(1 - p)^k` (`od04_recovers_yao_xor_bound`).

**Scope boundary.** The non-uniform block-fixing reduction operates over finite `B2Circuit`s
with zero additional gates (`C'.size ≤ C.size ≤ s`). All parameter dependencies (`p`, `k`, `ε`,
`funcBias f`, and `majorityCircuitSizeBound`) are explicit.
-/

namespace PNP.OD04HardcoreAmplificationCore

open scoped BigOperators
open PNP.NearMaxCircuitAndLinearBounds
open PNP.ImpagliazzoHardcoreCore
open PNP.OD04NoiseStabilityCore

/-! ## Section 1: Finite-Sum Bridges and Zero-Overhead Block Restriction -/

section BridgesAndBlockFixing

/-- Exact bridge from `List.sum` over a duplicate-free complete list to `Finset.univ` sum in `ℝ`. -/
theorem list_map_sum_eq_fintype_sum {α : Type*} [Fintype α] [DecidableEq α]
    (L : List α) (hnodup : L.Nodup) (hmem : ∀ a : α, a ∈ L) (h : α → ℝ) :
    (L.map h).sum = ∑ a : α, h a := by
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp [hmem a]

/-- Cast `sumVecsQ n μ` from `ℚ` to `ℝ` as a `Fintype` sum over `Fin n → Bool`. -/
theorem sumVecsQ_cast_real (n : Nat) (μ : (Fin n → Bool) → ℚ) :
    ((sumVecsQ n μ : ℚ) : ℝ) = ∑ x : Fin n → Bool, (μ x : ℝ) := by
  unfold sumVecsQ
  have hcast : ∀ L : List (Fin n → Bool),
      (((L.map μ).sum : ℚ) : ℝ) = (L.map fun x => (μ x : ℝ)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih]
  rw [hcast]
  exact list_map_sum_eq_fintype_sum (allVecs n) (allVecs_nodup n) (fun x => mem_allVecs x) _

/-- Exact bridge from `countVecs n p` (cast to `ℝ`) to a `Fintype` indicator sum. -/
theorem countVecs_cast_real (n : Nat) (p : (Fin n → Bool) → Bool) :
    (countVecs n p : ℝ) = ∑ x : Fin n → Bool, if p x then (1 : ℝ) else 0 := by
  unfold countVecs
  have hlist : ∀ L : List (Fin n → Bool),
      ((L.filter p).length : ℝ) = (L.map fun x => if p x then (1 : ℝ) else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases p x <;> simp [ih]
        ring
  rw [hlist]
  exact list_map_sum_eq_fintype_sum (allVecs n) (allVecs_nodup n) (fun x => mem_allVecs x) _

/-- Exact bridge from `countTuples k n p` (cast to `ℝ`) to a `Fintype` indicator sum. -/
theorem countTuples_cast_real (k n : Nat) (p : (Fin k → Fin n → Bool) → Bool) :
    (countTuples k n p : ℝ) = ∑ xs : Fin k → Fin n → Bool, if p xs then (1 : ℝ) else 0 := by
  unfold countTuples
  have hlist : ∀ L : List (Fin k → Fin n → Bool),
      ((L.filter p).length : ℝ) = (L.map fun xs => if p xs then (1 : ℝ) else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases p x <;> simp [ih]
        ring
  rw [hlist]
  exact list_map_sum_eq_fintype_sum (allTuples k n) (allTuples_nodup k n)
    (fun xs => mem_allTuples xs) _

/-- Zero-gate constant `B2Circuit` on `n` inputs returning `b`. -/
def constB2Circuit (n : Nat) (b : Bool) : B2Circuit :=
  { varCount := n, gates := [], out := .const b }

/-- `constB2Circuit n b` is always well-formed. -/
theorem constB2Circuit_wellFormed (n : Nat) (b : Bool) :
    (constB2Circuit n b).WellFormed :=
  ⟨rfl, fun i => Fin.elim0 i⟩

/-- `constB2Circuit n b` has `varCount = n`. -/
@[simp] theorem constB2Circuit_varCount (n : Nat) (b : Bool) :
    (constB2Circuit n b).varCount = n := rfl

/-- `constB2Circuit n b` has gate count `0`. -/
@[simp] theorem constB2Circuit_size (n : Nat) (b : Bool) :
    (constB2Circuit n b).size = 0 := rfl

/-- Evaluating `constB2Circuit n b` on any vector `x` returns `b`. -/
@[simp] theorem constB2Circuit_eval {n : Nat} (b : Bool) (x : Fin n → Bool) :
    evalB2Vec (constB2Circuit n b) x = b := by
  rfl

/-- Prefix word consisting of the first `j` blocks `xs 0, ..., xs (j - 1)`. -/
def prefixBlocksWord {k n : Nat} (j : Fin k) (xs : Fin k → Fin n → Bool) : Word :=
  (List.finRange j.val).flatMap fun i => vecToWord (xs ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩)

/-- Suffix word consisting of the trailing `k - 1 - j` blocks `xs (j + 1), ..., xs (k - 1)`. -/
def suffixBlocksWord {k n : Nat} (j : Fin k) (xs : Fin k → Fin n → Bool) : Word :=
  (List.finRange (k - 1 - j.val)).flatMap fun i =>
    vecToWord (xs ⟨j.val + 1 + i.val, by omega⟩)

/-- Length of `prefixBlocksWord j xs` is `j.val * n`. -/
theorem prefixBlocksWord_length {k n : Nat} (j : Fin k) (xs : Fin k → Fin n → Bool) :
    (prefixBlocksWord j xs).length = j.val * n := by
  unfold prefixBlocksWord
  rw [List.length_flatMap]
  have hmap : ((List.finRange j.val).map fun i =>
      (vecToWord (xs ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩)).length) =
      List.replicate j.val n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [vecToWord_length]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Length of `suffixBlocksWord j xs` is `(k - 1 - j.val) * n`. -/
theorem suffixBlocksWord_length {k n : Nat} (j : Fin k) (xs : Fin k → Fin n → Bool) :
    (suffixBlocksWord j xs).length = (k - 1 - j.val) * n := by
  unfold suffixBlocksWord
  rw [List.length_flatMap]
  have hmap : ((List.finRange (k - 1 - j.val)).map fun i =>
      (vecToWord (xs ⟨j.val + 1 + i.val, by omega⟩)).length) =
      List.replicate (k - 1 - j.val) n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [vecToWord_length]
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem flatMap_const_len_getElem {α : Type*} (m n : Nat) (f : Fin m → List α)
    (hlen : ∀ i : Fin m, (f i).length = n) (idx : Nat) (hidx : idx < m * n) :
    GetElem.getElem ((List.finRange m).flatMap f) idx (by
      rw [List.length_flatMap]
      have hmap : ((List.finRange m).map fun i => (f i).length) = List.replicate m n := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp [hlen]
      rw [hmap, List.sum_replicate, smul_eq_mul]; exact hidx) =
    GetElem.getElem (f ⟨idx / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ hidx)⟩) (idx % n) (by
      rw [hlen]; exact Nat.mod_lt idx (by
        cases n with
        | zero => simp at hidx
        | succ n' => exact Nat.succ_pos n')) := by
  have hn : 0 < n := by
    cases n with
    | zero => simp at hidx
    | succ n' => exact Nat.succ_pos n'
  induction m generalizing idx with
  | zero => simp at hidx
  | succ m ih =>
      have hsplit : (List.finRange (m + 1)).flatMap f =
          f 0 ++ (List.finRange m).flatMap (fun i : Fin m => f i.succ) := by
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      have hlen_tail : ((List.finRange m).flatMap (fun i : Fin m => f i.succ)).length = m * n := by
        rw [List.length_flatMap]
        have hmap : ((List.finRange m).map fun i : Fin m => (f i.succ).length) =
            List.replicate m n := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2; simp [hlen]
        rw [hmap, List.sum_replicate, smul_eq_mul]
      have hlt_app : idx < (f 0 ++ (List.finRange m).flatMap (fun i : Fin m => f i.succ)).length := by
        rw [List.length_append, hlen 0, hlen_tail]
        rw [Nat.succ_mul] at hidx
        omega
      have heq_get :
          GetElem.getElem ((List.finRange (m + 1)).flatMap f) idx (by
            rw [hsplit]; exact hlt_app) =
          GetElem.getElem (f 0 ++ (List.finRange m).flatMap (fun i : Fin m => f i.succ)) idx hlt_app := by
        congr 1
      rw [heq_get]
      by_cases hlt : idx < n
      · rw [List.getElem_append_left (by rw [hlen 0]; exact hlt)]
        have hdiv : idx / n = 0 := Nat.div_eq_of_lt hlt
        have hmod : idx % n = idx := Nat.mod_eq_of_lt hlt
        have hf0 : (⟨idx / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (m + 1) n ▸ hidx)⟩ : Fin (m + 1)) = 0 :=
          Fin.ext hdiv
        simp only [hf0, hmod]
      · have hge : n ≤ idx := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right (by rw [hlen 0]; exact hge)]
        have hsub_lt : idx - n < m * n := by rw [Nat.succ_mul] at hidx; omega
        have hrec := ih (fun i : Fin m => f i.succ) (fun i => hlen i.succ) (idx - n) hsub_lt
        have hidx_eq : idx - (f 0).length = idx - n := by rw [hlen 0]
        have hdiv : idx / n = (idx - n) / n + 1 := by
          have : idx = (idx - n) + n := by omega
          conv_lhs => rw [this]
          exact Nat.add_div_right (idx - n) hn
        have hmod : idx % n = (idx - n) % n := by
          have : idx = (idx - n) + n := by omega
          conv_lhs => rw [this]
          exact Nat.add_mod_right (idx - n) n
        have hfS : (⟨idx / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (m + 1) n ▸ hidx)⟩ : Fin (m + 1)) =
            Fin.succ ⟨(idx - n) / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ hsub_lt)⟩ :=
          Fin.ext hdiv
        simp only [hidx_eq]
        rw [hrec]
        simp only [hfS, hmod]

/-- Exact word decomposition of `concatVecs (Function.update xs j y)` around block `j`. -/
theorem vecToWord_concatVecs_update {k n : Nat} (xs : Fin k → Fin n → Bool)
    (j : Fin k) (y : Fin n → Bool) :
    vecToWord (concatVecs (Function.update xs j y)) =
      prefixBlocksWord j xs ++ (vecToWord y ++ suffixBlocksWord j xs) := by
  apply List.ext_getElem
  · rw [vecToWord_length, List.length_append, List.length_append, prefixBlocksWord_length,
      vecToWord_length, suffixBlocksWord_length]
    have hj : j.val < k := j.isLt
    have hsum : j.val * n + (n + (k - 1 - j.val) * n) = (j.val + 1 + (k - 1 - j.val)) * n := by ring
    rw [hsum, show j.val + 1 + (k - 1 - j.val) = k by omega]
  · intro idx h1 h2
    have hidx : idx < k * n := by rwa [vecToWord_length] at h1
    have hn : 0 < n := by
      cases n with
      | zero => simp at hidx
      | succ n' => exact Nat.succ_pos n'
    simp only [vecToWord, List.getElem_ofFn, concatVecs]
    by_cases hlt1 : idx < j.val * n
    · rw [List.getElem_append_left (by rw [prefixBlocksWord_length]; exact hlt1)]
      have hget := flatMap_const_len_getElem j.val n
        (fun i => vecToWord (xs ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩))
        (fun i => vecToWord_length _) idx hlt1
      refine Eq.trans ?_ hget.symm
      simp only [vecToWord, List.getElem_ofFn]
      have hdiv_lt : idx / n < j.val :=
        Nat.div_lt_of_lt_mul (Nat.mul_comm j.val n ▸ hlt1)
      have hne : (⟨idx / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ hidx)⟩ : Fin k) ≠ j := by
        intro heq
        have := congrArg Fin.val heq
        dsimp at this; omega
      rw [Function.update_of_ne hne]
    · have hge1 : j.val * n ≤ idx := Nat.le_of_not_lt hlt1
      rw [List.getElem_append_right (by rw [prefixBlocksWord_length]; exact hge1)]
      simp only [prefixBlocksWord_length]
      by_cases hlt2 : idx - j.val * n < n
      · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hlt2)]
        simp only [List.getElem_ofFn]
        have hdiv : idx / n = j.val := by
          have h1' : idx = n * j.val + (idx - j.val * n) := by rw [Nat.mul_comm]; omega
          conv_lhs => rw [h1']
          rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hlt2, add_zero]
        have hmod : idx % n = idx - j.val * n := by
          have h1' : idx = n * j.val + (idx - j.val * n) := by rw [Nat.mul_comm]; omega
          conv_lhs => rw [h1']
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
        have hfeq : (⟨idx / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ hidx)⟩ : Fin k) = j :=
          Fin.ext hdiv
        rw [hfeq, Function.update_self]
        congr 1; exact Fin.ext hmod
      · have hge2 : n ≤ idx - j.val * n := Nat.le_of_not_lt hlt2
        rw [List.getElem_append_right (by simp only [List.length_ofFn]; exact hge2)]
        simp only [List.length_ofFn]
        set rem := idx - j.val * n - n
        have hrem_lt : rem < (k - 1 - j.val) * n := by
          have htot : j.val * n + n + (k - 1 - j.val) * n = k * n := by
            have : j.val + 1 + (k - 1 - j.val) = k := by have := j.isLt; omega
            calc j.val * n + n + (k - 1 - j.val) * n
                = (j.val + 1 + (k - 1 - j.val)) * n := by ring
              _ = k * n := by rw [this]
          omega
        have hget := flatMap_const_len_getElem (k - 1 - j.val) n
          (fun i => vecToWord (xs ⟨j.val + 1 + i.val, by omega⟩))
          (fun i => vecToWord_length _) rem hrem_lt
        refine Eq.trans ?_ hget.symm
        simp only [vecToWord, List.getElem_ofFn]
        have hidx_eq : idx = (j.val + 1) * n + rem := by
          have : (j.val + 1) * n = j.val * n + n := by ring
          omega
        have hdiv : idx / n = j.val + 1 + rem / n := by
          conv_lhs => rw [hidx_eq, Nat.mul_comm (j.val + 1) n]
          rw [Nat.mul_add_div hn]
        have hmod : idx % n = rem % n := by
          conv_lhs => rw [hidx_eq, Nat.mul_comm (j.val + 1) n]
          rw [Nat.mul_add_mod]
        have hne : (⟨idx / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ hidx)⟩ : Fin k) ≠ j := by
          intro heq
          have hval : j.val + 1 + rem / n = j.val := by
            simpa [hdiv] using congrArg Fin.val heq
          exact Nat.ne_of_gt
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self j.val) (Nat.le_add_right _ _)) hval
        rw [Function.update_of_ne hne]
        congr 1
        · exact Fin.ext hdiv
        · exact Fin.ext hmod

/-- Fix all `k - 1` input blocks other than `j` of a `(k * n)`-input `B2Circuit` `C` to `xs`,
producing an `n`-input `B2Circuit` with zero additional gates. -/
def fixOtherBlocksB2 {k n : Nat} (C : B2Circuit) (j : Fin k) (xs : Fin k → Fin n → Bool) :
    B2Circuit :=
  fixSuffixB2 (fixPrefixB2 C (prefixBlocksWord j xs)) (suffixBlocksWord j xs)

/-- `fixOtherBlocksB2 C j xs` preserves well-formedness. -/
theorem fixOtherBlocksB2_wellFormed {k n : Nat} {C : B2Circuit} (hwf : C.WellFormed)
    (hvc : C.varCount = k * n) (j : Fin k) (xs : Fin k → Fin n → Bool) :
    (fixOtherBlocksB2 C j xs).WellFormed := by
  have hp_le : (prefixBlocksWord j xs).length ≤ C.varCount := by
    rw [prefixBlocksWord_length, hvc]
    exact Nat.mul_le_mul_right n (Nat.le_of_lt j.isLt)
  have hpre_wf : (fixPrefixB2 C (prefixBlocksWord j xs)).WellFormed :=
    fixPrefixB2_wellFormed hwf hp_le
  have hs_le : (suffixBlocksWord j xs).length ≤ (fixPrefixB2 C (prefixBlocksWord j xs)).varCount := by
    rw [fixPrefixB2_varCount hp_le, prefixBlocksWord_length, suffixBlocksWord_length, hvc]
    have hj : j.val < k := j.isLt
    have : j.val + 1 + (k - 1 - j.val) = k := by omega
    have hmul : (k - 1 - j.val) * n + j.val * n + n = k * n := by
      calc (k - 1 - j.val) * n + j.val * n + n
          = (j.val + 1 + (k - 1 - j.val)) * n := by ring
        _ = k * n := by rw [this]
    omega
  exact fixSuffixB2_wellFormed hpre_wf hs_le

/-- `fixOtherBlocksB2 C j xs` has exact `varCount = n`. -/
theorem fixOtherBlocksB2_varCount {k n : Nat} {C : B2Circuit} (hvc : C.varCount = k * n)
    (j : Fin k) (xs : Fin k → Fin n → Bool) :
    (fixOtherBlocksB2 C j xs).varCount = n := by
  have hp_le : (prefixBlocksWord j xs).length ≤ C.varCount := by
    rw [prefixBlocksWord_length, hvc]
    exact Nat.mul_le_mul_right n (Nat.le_of_lt j.isLt)
  have hs_le : (suffixBlocksWord j xs).length ≤ (fixPrefixB2 C (prefixBlocksWord j xs)).varCount := by
    rw [fixPrefixB2_varCount hp_le, prefixBlocksWord_length, suffixBlocksWord_length, hvc]
    have hj : j.val < k := j.isLt
    have hmul : (k - 1 - j.val) * n + j.val * n + n = k * n := by
      calc (k - 1 - j.val) * n + j.val * n + n
          = (j.val + 1 + (k - 1 - j.val)) * n := by ring
        _ = k * n := by rw [show j.val + 1 + (k - 1 - j.val) = k by omega]
    omega
  dsimp only [fixOtherBlocksB2]
  rw [fixSuffixB2_varCount hs_le, fixPrefixB2_varCount hp_le, prefixBlocksWord_length,
    suffixBlocksWord_length, hvc]
  have hj : j.val < k := j.isLt
  have hmul : (k - 1 - j.val) * n + j.val * n + n = k * n := by
    calc (k - 1 - j.val) * n + j.val * n + n
        = (j.val + 1 + (k - 1 - j.val)) * n := by ring
      _ = k * n := by rw [show j.val + 1 + (k - 1 - j.val) = k by omega]
  omega

/-- `fixOtherBlocksB2 C j xs` incurs **zero gate overhead** (`size ≤ C.size`). -/
theorem fixOtherBlocksB2_size_le {k n : Nat} (C : B2Circuit) (j : Fin k)
    (xs : Fin k → Fin n → Bool) :
    (fixOtherBlocksB2 C j xs).size ≤ C.size :=
  Nat.le_trans (fixSuffixB2_size_le _ _) (fixPrefixB2_size_le C _)

/-- Evaluating `fixOtherBlocksB2 C j xs` on `y` equals evaluating `C` on
`concatVecs (Function.update xs j y)`. -/
theorem fixOtherBlocksB2_eval {k n : Nat} {C : B2Circuit} (hwf : C.WellFormed)
    (hvc : C.varCount = k * n) (j : Fin k) (xs : Fin k → Fin n → Bool) (y : Fin n → Bool) :
    evalB2Vec (fixOtherBlocksB2 C j xs) y =
      evalB2Vec C (concatVecs (Function.update xs j y)) := by
  have hp_le : (prefixBlocksWord j xs).length ≤ C.varCount := by
    rw [prefixBlocksWord_length, hvc]
    exact Nat.mul_le_mul_right n (Nat.le_of_lt j.isLt)
  have hpre_wf : (fixPrefixB2 C (prefixBlocksWord j xs)).WellFormed :=
    fixPrefixB2_wellFormed hwf hp_le
  have hj : j.val < k := j.isLt
  have hmul : j.val * n + (n + (k - 1 - j.val) * n) = k * n := by
    calc j.val * n + (n + (k - 1 - j.val) * n)
        = (j.val + 1 + (k - 1 - j.val)) * n := by ring
      _ = k * n := by rw [show j.val + 1 + (k - 1 - j.val) = k by omega]
  have hs_len : (vecToWord y).length + (suffixBlocksWord j xs).length =
      (fixPrefixB2 C (prefixBlocksWord j xs)).varCount := by
    rw [fixPrefixB2_varCount hp_le, vecToWord_length, prefixBlocksWord_length,
      suffixBlocksWord_length, hvc]
    omega
  have hp_len : (prefixBlocksWord j xs).length + (vecToWord y ++ suffixBlocksWord j xs).length =
      C.varCount := by
    rw [List.length_append, prefixBlocksWord_length, vecToWord_length, suffixBlocksWord_length, hvc]
    exact hmul
  dsimp only [evalB2Vec, fixOtherBlocksB2]
  rw [fixSuffixB2_eval hpre_wf hs_len, fixPrefixB2_eval hwf hp_len, vecToWord_concatVecs_update]

end BridgesAndBlockFixing

/-! ## Section 2: Real-Valued Hardcore Measure Interface and Bridges -/

section HardcoreMeasureInterface

/-- Real-valued `(s, ε)`-hardcore measure `μ : (Fin n → Bool) → ℝ` of exact density `p ∈ (0, 1]`
for `f : (Fin n → Bool) → Bool` against `B2Circuit`s of size `≤ s`. -/
def IsRealHardcoreMeasure {n : Nat} (f : (Fin n → Bool) → Bool)
    (μ : (Fin n → Bool) → ℝ) (s : Nat) (p ε : ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧
  (∀ x : Fin n → Bool, 0 ≤ μ x ∧ μ x ≤ 1) ∧
  uniformExpect μ = p ∧
  ∀ C : B2Circuit, C.WellFormed → C.varCount = n → C.size ≤ s →
    |uniformExpect (fun x => μ x * bitToSign (evalB2Vec C x) * bitToSign (f x))| ≤ 2 * ε * p

/-- Two-sided bias bound on any real-valued `(s, ε)`-hardcore measure `μ`, obtained by applying
hardcoreness to the size-0 constant circuit `constB2Circuit n true`. -/
theorem IsRealHardcoreMeasure.abs_bias_le {n s : Nat} {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℝ} {p ε : ℝ} (hμ : IsRealHardcoreMeasure f μ s p ε) :
    |uniformExpect (fun x => μ x * bitToSign (f x))| ≤ 2 * ε * p := by
  have h := hμ.2.2.2.2 (constB2Circuit n true) (constB2Circuit_wellFormed n true)
    (constB2Circuit_varCount n true) (Nat.zero_le s)
  have heq : (fun x : Fin n → Bool =>
      μ x * bitToSign (evalB2Vec (constB2Circuit n true) x) * bitToSign (f x)) =
      fun x => μ x * bitToSign (f x) := by
    funext x
    rw [constB2Circuit_eval]
    simp [bitToSign]
  rwa [heq] at h

/-- **Exact Bridge from `ImpagliazzoHardcoreCore` (`realHardcoreMeasure_of_impagliazzo`):**
Any `δ`-dense `(s, ε)`-hardcore measure `μ : (Fin n → Bool) → ℚ` from
`PNP.ImpagliazzoHardcoreCore` rescales cleanly to an exact-density `IsRealHardcoreMeasure` at
density `p = (δ : ℝ)` without losing circuit size or accuracy. -/
theorem realHardcoreMeasure_of_impagliazzo {n s : Nat} {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℚ} {δ ε : ℚ}
    (hδ0 : (0 : ℚ) < δ) (hδ1 : δ ≤ 1)
    (hdense : IsDenseMeasure μ δ) (hhc : IsHardcoreMeasure f μ s ε) :
    ∃ μ' : (Fin n → Bool) → ℝ, IsRealHardcoreMeasure f μ' s (δ : ℝ) (ε : ℝ) := by
  set M : ℝ := uniformExpect (fun x => (μ x : ℝ))
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hM_ge : (δ : ℝ) ≤ M := by
    have hq : ((δ : ℚ) : ℝ) * (((2 ^ n : Nat) : ℚ) : ℝ) ≤ ((sumVecsQ n μ : ℚ) : ℝ) := by
      exact_mod_cast hdense.2
    rw [sumVecsQ_cast_real] at hq
    push_cast at hq
    dsimp only [M, uniformExpect]
    have hmul := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)
    have hcancel : ((2 : ℝ) ^ n)⁻¹ * ((δ : ℝ) * (2 : ℝ) ^ n) = (δ : ℝ) := by
      field_simp [h2n_pos.ne']
    linarith
  have hδ0_r : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  have hδ1_r : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have hM_pos : 0 < M := lt_of_lt_of_le hδ0_r hM_ge
  let c : ℝ := (δ : ℝ) / M
  have hc0 : 0 < c := div_pos hδ0_r hM_pos
  have hc1 : c ≤ 1 := (div_le_one hM_pos).mpr hM_ge
  let μ' : (Fin n → Bool) → ℝ := fun x => c * (μ x : ℝ)
  refine ⟨μ', hδ0_r, hδ1_r, ?_, ?_, ?_⟩
  · intro x
    have hx0 : (0 : ℝ) ≤ (μ x : ℝ) := by exact_mod_cast (hdense.1 x).1
    have hx1 : (μ x : ℝ) ≤ 1 := by exact_mod_cast (hdense.1 x).2
    exact ⟨mul_nonneg (le_of_lt hc0) hx0, by nlinarith⟩
  · dsimp only [μ']
    rw [uniformExpect_mul_left]
    change c * M = (δ : ℝ)
    dsimp only [c]
    field_simp [hM_pos.ne']
  · intro C hC_wf hC_vc hC_sz
    have hcorr_upper : ∀ D : B2Circuit, D.WellFormed → D.varCount = n → D.size ≤ s →
        uniformExpect (fun x => (μ x : ℝ) * bitToSign (evalB2Vec D x) * bitToSign (f x)) ≤
          2 * (ε : ℝ) * M := by
      intro D hD_wf hD_vc hD_sz
      have hagree := hhc D hD_wf hD_vc hD_sz
      have hagree_r : ((agreeMeasure μ D f : ℚ) : ℝ) ≤
          ((((1 / 2 + ε) * sumVecsQ n μ : ℚ) : ℝ)) := by
        exact_mod_cast hagree
      push_cast at hagree_r
      rw [sumVecsQ_cast_real] at hagree_r
      have hag_sum : ((agreeMeasure μ D f : ℚ) : ℝ) =
          ∑ x : Fin n → Bool, if evalB2Vec D x = f x then (μ x : ℝ) else 0 := by
        unfold agreeMeasure
        rw [sumVecsQ_cast_real]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      rw [hag_sum] at hagree_r
      have hcorr_eq :
          (∑ x : Fin n → Bool, (μ x : ℝ) * bitToSign (evalB2Vec D x) * bitToSign (f x)) =
            2 * (∑ x : Fin n → Bool, if evalB2Vec D x = f x then (μ x : ℝ) else 0) -
              ∑ x : Fin n → Bool, (μ x : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        cases evalB2Vec D x <;> cases f x <;> simp [bitToSign] <;> ring
      have hsum_le :
          ∑ x : Fin n → Bool, (μ x : ℝ) * bitToSign (evalB2Vec D x) * bitToSign (f x) ≤
            2 * (ε : ℝ) * ∑ x : Fin n → Bool, (μ x : ℝ) := by
        linarith
      dsimp only [M, uniformExpect]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)
      linarith
    have hpos_dir := hcorr_upper C hC_wf hC_vc hC_sz
    have hneg_dir :
        -(uniformExpect (fun x => (μ x : ℝ) * bitToSign (evalB2Vec C x) * bitToSign (f x))) ≤
          2 * (ε : ℝ) * M := by
      have hneg := hcorr_upper (negateOutB2 C) (negateOutB2_wellFormed hC_wf)
        (by rw [negateOutB2_varCount]; exact hC_vc)
        (by rw [negateOutB2_size]; exact hC_sz)
      have hrew : (fun x : Fin n → Bool =>
          (μ x : ℝ) * bitToSign (evalB2Vec (negateOutB2 C) x) * bitToSign (f x)) =
          fun x => (-1 : ℝ) * ((μ x : ℝ) * bitToSign (evalB2Vec C x) * bitToSign (f x)) := by
        funext x
        dsimp only [evalB2Vec]
        rw [negateOutB2_eval, bitToSign_not]; ring
      rw [hrew, uniformExpect_mul_left] at hneg
      linarith
    have habs :
        |uniformExpect (fun x => (μ x : ℝ) * bitToSign (evalB2Vec C x) * bitToSign (f x))| ≤
          2 * (ε : ℝ) * M := abs_le.mpr ⟨by linarith, hpos_dir⟩
    have hscale :
        uniformExpect (fun x => μ' x * bitToSign (evalB2Vec C x) * bitToSign (f x)) =
          c * uniformExpect (fun x => (μ x : ℝ) * bitToSign (evalB2Vec C x) * bitToSign (f x)) := by
      dsimp only [μ']
      rw [← uniformExpect_mul_left]
      congr 1; funext x; ring
    rw [hscale, abs_mul, abs_of_pos hc0]
    have hcm : c * (2 * (ε : ℝ) * M) = 2 * (ε : ℝ) * (δ : ℝ) := by
      dsimp only [c]; field_simp [hM_pos.ne']
    calc
      c * |uniformExpect (fun x => (μ x : ℝ) * bitToSign (evalB2Vec C x) * bitToSign (f x))|
          ≤ c * (2 * (ε : ℝ) * M) := mul_le_mul_of_nonneg_left habs (le_of_lt hc0)
      _ = 2 * (ε : ℝ) * (δ : ℝ) := hcm

/-- Explicit `p`-dense `(s, ε)`-hardcore subset `H : (Fin n → Bool) → Bool` for `f`
(parametrized directly by its density lower bound `p`, covering both `p = δ / 2` from
`ImpagliazzoHardcoreCore.IsHardcoreSet` and `p = 2δ` hardcore sets). -/
def IsExplicitHardcoreSet {n : Nat} (f : (Fin n → Bool) → Bool)
    (H : (Fin n → Bool) → Bool) (s : Nat) (p ε : ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧
  p * (2 : ℝ) ^ n ≤ (countVecs n H : ℝ) ∧
  ∀ C : B2Circuit, C.WellFormed → C.varCount = n → C.size ≤ s →
    (countVecs n (fun x => H x && decide (evalB2Vec C x = f x)) : ℝ) ≤
      (1 / 2 + ε) * (countVecs n H : ℝ)

/-- Every explicit `p`-dense `(s, ε)`-hardcore subset `H` induces an exact-density
`IsRealHardcoreMeasure f μ s p ε`. -/
theorem realHardcoreMeasure_of_explicitHardcoreSet {n s : Nat} {f : (Fin n → Bool) → Bool}
    {H : (Fin n → Bool) → Bool} {p ε : ℝ} (hH : IsExplicitHardcoreSet f H s p ε) :
    ∃ μ : (Fin n → Bool) → ℝ, IsRealHardcoreMeasure f μ s p ε := by
  let μ0 : (Fin n → Bool) → ℝ := fun x => if H x then 1 else 0
  set M : ℝ := uniformExpect μ0
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcnt_eq : (countVecs n H : ℝ) = ∑ x : Fin n → Bool, μ0 x := countVecs_cast_real n H
  have hM_ge : p ≤ M := by
    dsimp only [M, uniformExpect]
    rw [← hcnt_eq]
    have hmul := mul_le_mul_of_nonneg_left hH.2.2.1 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)
    have hcancel : ((2 : ℝ) ^ n)⁻¹ * (p * (2 : ℝ) ^ n) = p := by field_simp [h2n_pos.ne']
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le hH.1 hM_ge
  let c : ℝ := p / M
  have hc0 : 0 < c := div_pos hH.1 hM_pos
  have hc1 : c ≤ 1 := (div_le_one hM_pos).mpr hM_ge
  let μ : (Fin n → Bool) → ℝ := fun x => c * μ0 x
  refine ⟨μ, hH.1, hH.2.1, ?_, ?_, ?_⟩
  · intro x
    dsimp only [μ, μ0]
    cases H x
    · simp
    · simp; exact ⟨le_of_lt hc0, hc1⟩
  · dsimp only [μ]
    rw [uniformExpect_mul_left]
    change c * M = p
    dsimp only [c]; field_simp [hM_pos.ne']
  · intro C hC_wf hC_vc hC_sz
    have hcorr_upper : ∀ D : B2Circuit, D.WellFormed → D.varCount = n → D.size ≤ s →
        uniformExpect (fun x => μ0 x * bitToSign (evalB2Vec D x) * bitToSign (f x)) ≤
          2 * ε * M := by
      intro D hD_wf hD_vc hD_sz
      have hagree := hH.2.2.2 D hD_wf hD_vc hD_sz
      rw [countVecs_cast_real, hcnt_eq] at hagree
      have hcorr_eq :
          (∑ x : Fin n → Bool, μ0 x * bitToSign (evalB2Vec D x) * bitToSign (f x)) =
            2 * (∑ x : Fin n → Bool,
              if (H x && decide (evalB2Vec D x = f x)) = true then (1 : ℝ) else 0) -
            ∑ x : Fin n → Bool, μ0 x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [μ0]
        cases H x <;> cases evalB2Vec D x <;> cases f x <;> simp [bitToSign] <;> norm_num
      have hsum_le :
          ∑ x : Fin n → Bool, μ0 x * bitToSign (evalB2Vec D x) * bitToSign (f x) ≤
            2 * ε * ∑ x : Fin n → Bool, μ0 x := by linarith
      dsimp only [M, uniformExpect]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)
      linarith
    have hpos_dir := hcorr_upper C hC_wf hC_vc hC_sz
    have hneg_dir :
        -(uniformExpect (fun x => μ0 x * bitToSign (evalB2Vec C x) * bitToSign (f x))) ≤
          2 * ε * M := by
      have hneg := hcorr_upper (negateOutB2 C) (negateOutB2_wellFormed hC_wf)
        (by rw [negateOutB2_varCount]; exact hC_vc)
        (by rw [negateOutB2_size]; exact hC_sz)
      have hrew : (fun x : Fin n → Bool =>
          μ0 x * bitToSign (evalB2Vec (negateOutB2 C) x) * bitToSign (f x)) =
          fun x => (-1 : ℝ) * (μ0 x * bitToSign (evalB2Vec C x) * bitToSign (f x)) := by
        funext x; dsimp only [evalB2Vec]; rw [negateOutB2_eval, bitToSign_not]; ring
      rw [hrew, uniformExpect_mul_left] at hneg
      linarith
    have habs :
        |uniformExpect (fun x => μ0 x * bitToSign (evalB2Vec C x) * bitToSign (f x))| ≤
          2 * ε * M := abs_le.mpr ⟨by linarith, hpos_dir⟩
    have hscale :
        uniformExpect (fun x => μ x * bitToSign (evalB2Vec C x) * bitToSign (f x)) =
          c * uniformExpect (fun x => μ0 x * bitToSign (evalB2Vec C x) * bitToSign (f x)) := by
      dsimp only [μ]; rw [← uniformExpect_mul_left]; congr 1; funext x; ring
    rw [hscale, abs_mul, abs_of_pos hc0]
    have hcm : c * (2 * ε * M) = 2 * ε * p := by dsimp only [c]; field_simp [hM_pos.ne']
    calc
      c * |uniformExpect (fun x => μ0 x * bitToSign (evalB2Vec C x) * bitToSign (f x))|
          ≤ c * (2 * ε * M) := mul_le_mul_of_nonneg_left habs (le_of_lt hc0)
      _ = 2 * ε * p := hcm

/-- Bridge from `ImpagliazzoHardcoreCore.IsHardcoreSet f H s δ ε` to
`IsExplicitHardcoreSet f H s (δ / 2) ε`. -/
theorem explicitHardcoreSet_of_impagliazzo {n s : Nat} {f : (Fin n → Bool) → Bool}
    {H : (Fin n → Bool) → Bool} {δ ε : ℚ}
    (hδ0 : (0 : ℚ) < δ) (hδ1 : δ ≤ 1) (hH : IsHardcoreSet f H s δ ε) :
    IsExplicitHardcoreSet f H s ((δ : ℝ) / 2) (ε : ℝ) := by
  have hδ0_r : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  have hδ1_r : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have hq : (((δ / 2 : ℚ) * ((2 ^ n : Nat) : ℚ) : ℚ) : ℝ) ≤ ((countVecs n H : ℚ) : ℝ) := by
      exact_mod_cast hH.1
    push_cast at hq
    exact hq
  · intro C hC_wf hC_vc hC_sz
    have hq := hH.2 C hC_wf hC_vc hC_sz
    have hr : (((countVecs n (fun x => H x && decide (evalB2Vec C x = f x)) : ℚ) : ℝ)) ≤
        ((((1 / 2 + ε) * (countVecs n H : ℚ) : ℚ) : ℝ)) := by exact_mod_cast hq
    push_cast at hr
    exact hr

end HardcoreMeasureInterface

/-! ## Section 3: O'Donnell's Generic Direct-Product Amplification Lemma -/

section DirectProductAmplification

/-- Direct-product composition `(g ∘ f^k)(x_1, …, x_k) = g(f(x_1), …, f(x_k))`. -/
def directProdComp {k n : Nat} (g : (Fin k → Bool) → Bool) (f : (Fin n → Bool) → Bool)
    (xs : Fin k → Fin n → Bool) : Bool :=
  g (fun i : Fin k => f (xs i))

/-- Distance of `f` from exact balance: `funcBias f = |𝔼[f_±]| / 2 = |Pr[f = true] - 1/2|`. -/
noncomputable def funcBias {n : Nat} (f : (Fin n → Bool) → Bool) : ℝ :=
  |uniformExpect (boolToSignFun f)| / 2

/-- `f` is balanced iff `funcBias f = 0`. -/
theorem funcBias_eq_zero_of_balanced {n : Nat} {f : (Fin n → Bool) → Bool}
    (hbal : uniformExpect (boolToSignFun f) = 0) :
    funcBias f = 0 := by
  simp [funcBias, hbal]

/-- Coordinate measure weight: `μ x` when `a = true` (hardcore), `1 - μ x` when `a = false` (easy). -/
def coordWeight {n : Nat} (μ : (Fin n → Bool) → ℝ) (a : Bool) (x : Fin n → Bool) : ℝ :=
  if a then μ x else 1 - μ x

/-- Product probability weight of tuple `xs` under mask `A` and measure `μ`. -/
noncomputable def tupleWeight {k n : Nat} (μ : (Fin n → Bool) → ℝ)
    (A : Fin k → Bool) (xs : Fin k → Fin n → Bool) : ℝ :=
  (((2 : ℝ) ^ n)⁻¹) ^ k * ∏ i : Fin k, coordWeight μ (A i) (xs i)

/-- `tupleWeight μ A xs ≥ 0` whenever `0 ≤ μ x ≤ 1`. -/
theorem tupleWeight_nonneg {k n : Nat} {μ : (Fin n → Bool) → ℝ}
    (hμ : ∀ x, 0 ≤ μ x ∧ μ x ≤ 1) (A : Fin k → Bool) (xs : Fin k → Fin n → Bool) :
    0 ≤ tupleWeight μ A xs := by
  unfold tupleWeight coordWeight
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
  split_ifs
  · exact (hμ (xs i)).1
  · linarith [(hμ (xs i)).2]

/-- Summing `tupleWeight μ A xs` over all masks `A : Fin k → Bool` recovers the uniform weight
`(2^n)^{-k}` on `(Fin n → Bool)^k`. -/
theorem sum_tupleWeight_masks {k n : Nat} (μ : (Fin n → Bool) → ℝ)
    (xs : Fin k → Fin n → Bool) :
    ∑ A : Fin k → Bool, tupleWeight μ A xs = (((2 : ℝ) ^ n)⁻¹) ^ k := by
  unfold tupleWeight
  rw [← Finset.mul_sum]
  have hprod :
      ∑ A : Fin k → Bool, ∏ i : Fin k, coordWeight μ (A i) (xs i) =
        ∏ i : Fin k, ∑ b : Bool, coordWeight μ b (xs i) :=
    (Fintype.prod_sum (fun (i : Fin k) (b : Bool) => coordWeight μ b (xs i))).symm
  rw [hprod]
  have h1 : ∀ i : Fin k, ∑ b : Bool, coordWeight μ b (xs i) = 1 := by
    intro i; simp [coordWeight]
  simp only [h1, Finset.prod_const_one, mul_one]

/-- Expectation of a product of per-coordinate functions under `tupleWeight μ A`. -/
theorem sum_tupleWeight_prod {k n : Nat} (μ : (Fin n → Bool) → ℝ)
    (A : Fin k → Bool) (F : Fin k → (Fin n → Bool) → ℝ) :
    ∑ xs : Fin k → Fin n → Bool, tupleWeight μ A xs * ∏ i : Fin k, F i (xs i) =
      ∏ i : Fin k, uniformExpect (fun x => coordWeight μ (A i) x * F i x) := by
  unfold tupleWeight
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (x : Fin n → Bool) => coordWeight μ (A i) x * F i x)]
  unfold uniformExpect
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Total mass of `tupleWeight μ A` over all tuples equals `restrictProb p A`. -/
theorem sum_tupleWeight_tuples {k n : Nat} {μ : (Fin n → Bool) → ℝ} {p : ℝ}
    (hmean : uniformExpect μ = p) (A : Fin k → Bool) :
    ∑ xs : Fin k → Fin n → Bool, tupleWeight μ A xs = restrictProb p A := by
  have h := sum_tupleWeight_prod μ A (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  unfold restrictProb
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold coordWeight
  cases A i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [uniformExpect_sub, uniformExpect_const, hmean]
  · simp only [↓reduceIte, hmean]

/-- Hybrid functional `H_j` for `0 ≤ j ≤ k`: replaces `f(xs i)` with an independent uniform bit
`u i` on every hardcore coordinate `i` (`A i = true`) with `i.val < j`. -/
noncomputable def hybridCorr {k n : Nat} (μ : (Fin n → Bool) → ℝ)
    (f : (Fin n → Bool) → Bool) (g : (Fin k → Bool) → Bool)
    (C : B2Circuit) (A : Fin k → Bool) (j : Nat) : ℝ :=
  ∑ xs : Fin k → Fin n → Bool,
    tupleWeight μ A xs * bitToSign (evalB2Vec C (concatVecs xs)) *
      uniformExpect (fun u : Fin k → Bool =>
        boolToSignFun g (fun i : Fin k => if A i = true ∧ i.val < j then u i else f (xs i)))

/-- At `j = 0`, `hybridCorr` is the exact masked correlation of `C` with `g ∘ f^k`. -/
theorem hybridCorr_zero {k n : Nat} (μ : (Fin n → Bool) → ℝ)
    (f : (Fin n → Bool) → Bool) (g : (Fin k → Bool) → Bool)
    (C : B2Circuit) (A : Fin k → Bool) :
    hybridCorr μ f g C A 0 =
      ∑ xs : Fin k → Fin n → Bool,
        tupleWeight μ A xs * bitToSign (evalB2Vec C (concatVecs xs)) *
          boolToSignFun g (fun i : Fin k => f (xs i)) := by
  unfold hybridCorr
  refine Finset.sum_congr rfl fun xs _ => ?_
  congr 1
  have hconst : (fun u : Fin k → Bool =>
      boolToSignFun g (fun i : Fin k => if A i = true ∧ i.val < 0 then u i else f (xs i))) =
      fun _ => boolToSignFun g (fun i : Fin k => f (xs i)) := by
    funext u; simp
  rw [hconst, uniformExpect_const]

/-- At `j = k`, `hybridCorr` replaces every hardcore coordinate with a fresh uniform bit,
yielding `restrictedMean (boolToSignFun g) A (fun i => f (xs i))`. -/
theorem hybridCorr_full {k n : Nat} (μ : (Fin n → Bool) → ℝ)
    (f : (Fin n → Bool) → Bool) (g : (Fin k → Bool) → Bool)
    (C : B2Circuit) (A : Fin k → Bool) :
    hybridCorr μ f g C A k =
      ∑ xs : Fin k → Fin n → Bool,
        tupleWeight μ A xs * bitToSign (evalB2Vec C (concatVecs xs)) *
          restrictedMean (boolToSignFun g) A (fun i : Fin k => f (xs i)) := by
  unfold hybridCorr restrictedMean blend
  refine Finset.sum_congr rfl fun xs _ => ?_
  congr 1; congr 1; funext u; congr 1; funext i
  simp [i.isLt]

/-- One-bit decomposition of any `{±1}`-valued function of a single bit:
`h b - (h false + h true)/2 = ((h true - h false)/2) * bitToSign b`. -/
theorem single_bit_centered_decomp (h : Bool → ℝ) (b : Bool) :
    h b - (h false + h true) / 2 = ((h true - h false) / 2) * bitToSign b := by
  cases b <;> simp [bitToSign] <;> ring

/-- Equivalence splitting `Fin k → α` into coordinate `j` and the remaining coordinates
`{i : Fin k // i ≠ j}`. -/
def splitCoordEquiv {k : Nat} {α : Type*} (j : Fin k) :
    (α × ({i : Fin k // i ≠ j} → α)) ≃ (Fin k → α) where
  toFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  invFun xs := (xs j, fun i => xs i.1)
  left_inv := by
    rintro ⟨y, rest⟩
    ext
    · simp
    · rename_i i
      simp [i.2]
  right_inv := by
    intro xs
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [h]

/-- **Single Hybrid Step Bound (`hybridCorr_step_bound`):**
Replacing `f(xs j)` with an independent uniform bit `u j` at coordinate `j` changes `hybridCorr`
by `0` if `A j = false`, and by at most `2 * ε * restrictProb p A` if `A j = true`. -/
theorem hybridCorr_step_bound {k n s : Nat} {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℝ} {p ε : ℝ} (hμ : IsRealHardcoreMeasure f μ s p ε)
    (g : (Fin k → Bool) → Bool) {C : B2Circuit}
    (hC_wf : C.WellFormed) (hC_vc : C.varCount = k * n) (hC_sz : C.size ≤ s)
    (A : Fin k → Bool) (j : Fin k) :
    |hybridCorr μ f g C A j.val - hybridCorr μ f g C A (j.val + 1)| ≤
      if A j = true then 2 * ε * restrictProb p A else 0 := by
  by_cases hAj : A j = true
  · simp only [hAj, ↓reduceIte]
    unfold hybridCorr
    rw [← Finset.sum_sub_distrib]
    have hdiff_inner : ∀ xs : Fin k → Fin n → Bool,
        tupleWeight μ A xs * bitToSign (evalB2Vec C (concatVecs xs)) *
          uniformExpect (fun u : Fin k → Bool =>
            boolToSignFun g (fun i => if A i = true ∧ i.val < j.val then u i else f (xs i))) -
        tupleWeight μ A xs * bitToSign (evalB2Vec C (concatVecs xs)) *
          uniformExpect (fun u : Fin k → Bool =>
            boolToSignFun g (fun i => if A i = true ∧ i.val < j.val + 1 then u i else f (xs i))) =
        uniformExpect (fun u : Fin k → Bool =>
          tupleWeight μ A xs * bitToSign (evalB2Vec C (concatVecs xs)) *
            (((boolToSignFun g (Function.update
                (fun i => if A i = true ∧ i.val < j.val then u i else f (xs i)) j true) -
              boolToSignFun g (Function.update
                (fun i => if A i = true ∧ i.val < j.val then u i else f (xs i)) j false)) / 2) *
              bitToSign (f (xs j)))) := by
      intro xs
      let base : (Fin k → Bool) → Fin k → Bool := fun u i =>
        if A i = true ∧ i.val < j.val then u i else f (xs i)
      have h1 : ∀ u : Fin k → Bool,
          boolToSignFun g (fun i => if A i = true ∧ i.val < j.val then u i else f (xs i)) =
            boolToSignFun g (Function.update (base u) j (f (xs j))) := by
        intro u; congr 1; funext i
        by_cases hij : i = j
        · subst hij; simp [base]
        · simp [base, hij]
      have h2 : uniformExpect (fun u : Fin k → Bool =>
          boolToSignFun g (fun i => if A i = true ∧ i.val < j.val + 1 then u i else f (xs i))) =
          uniformExpect (fun u : Fin k → Bool =>
            (boolToSignFun g (Function.update (base u) j false) +
             boolToSignFun g (Function.update (base u) j true)) / 2) := by
        have heq_j : ∀ u : Fin k → Bool,
            (fun i => if A i = true ∧ i.val < j.val + 1 then u i else f (xs i)) =
              Function.update (base u) j (u j) := by
          intro u; funext i
          by_cases hij : i = j
          · subst hij; simp [hAj]
          · have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
            have hiff : i.val < j.val + 1 ↔ i.val < j.val := by omega
            simp [base, hij, hiff]
        simp_rw [heq_j]
        let eU := splitCoordEquiv (α := Bool) j
        unfold uniformExpect
        rw [← Equiv.sum_comp eU, ← Equiv.sum_comp eU, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Fintype.sum_bool, Fintype.sum_bool]
        congr 1
        have hupd : ∀ (b c : Bool) (rest : {i : Fin k // i ≠ j} → Bool),
            Function.update (base (eU (b, rest))) j c =
              Function.update (base (eU (false, rest))) j c := by
          intro b c rest; funext i
          by_cases hij : i = j
          · subst hij; simp
          · simp [base, hij, eU, splitCoordEquiv]
        have hself : ∀ (b : Bool) (rest : {i : Fin k // i ≠ j} → Bool),
            eU (b, rest) j = b := fun b rest => by simp [eU, splitCoordEquiv]
        simp_rw [hself]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun rest _ => ?_
        rw [hupd true true rest, hupd true false rest]
        ring
      rw [h2, ← mul_sub, ← uniformExpect_sub, ← uniformExpect_mul_left]
      congr 1; funext u
      rw [h1 u, single_bit_centered_decomp (fun b => boolToSignFun g (Function.update (base u) j b))
        (f (xs j))]
    simp_rw [hdiff_inner]
    rw [← uniformExpect_finset_sum]
    refine le_trans (abs_uniformExpect_le _) ?_
    have hconst_le :
        uniformExpect (fun u : Fin k → Bool =>
          |∑ xs : Fin k → Fin n → Bool,
            tupleWeight μ A xs * bitToSign (evalB2Vec C (concatVecs xs)) *
              (((boolToSignFun g (Function.update
                  (fun i => if A i = true ∧ i.val < j.val then u i else f (xs i)) j true) -
                boolToSignFun g (Function.update
                  (fun i => if A i = true ∧ i.val < j.val then u i else f (xs i)) j false)) / 2) *
                bitToSign (f (xs j)))|) ≤
          uniformExpect (fun _ : Fin k → Bool => 2 * ε * restrictProb p A) := by
      refine uniformExpect_mono fun u => ?_
      let eX := splitCoordEquiv (α := Fin n → Bool) j
      rw [← Equiv.sum_comp eX, Fintype.sum_prod_type, Finset.sum_comm]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hbound_rest : ∀ rest : {i : Fin k // i ≠ j} → Fin n → Bool,
          |∑ y : Fin n → Bool,
            tupleWeight μ A (eX (y, rest)) * bitToSign (evalB2Vec C (concatVecs (eX (y, rest)))) *
              (((boolToSignFun g (Function.update
                  (fun i => if A i = true ∧ i.val < j.val then u i else f (eX (y, rest) i))
                  j true) -
                boolToSignFun g (Function.update
                  (fun i => if A i = true ∧ i.val < j.val then u i else f (eX (y, rest) i))
                  j false)) / 2) *
                bitToSign (f (eX (y, rest) j)))| ≤
          (∏ i : {i : Fin k // i ≠ j},
            ((2 : ℝ) ^ n)⁻¹ * coordWeight μ (A i.1) (rest i)) * (2 * ε * p) := by
        intro rest
        let xs0 : Fin k → Fin n → Bool := eX (zeroVec n, rest)
        have hupd_eq : ∀ y : Fin n → Bool, eX (y, rest) = Function.update xs0 j y := by
          intro y; funext i
          by_cases hij : i = j
          · subst hij; simp [eX, splitCoordEquiv]
          · simp [xs0, eX, splitCoordEquiv, hij]
        let base_rest : Fin k → Bool := fun i =>
          if A i = true ∧ i.val < j.val then u i else f (xs0 i)
        have hbase_eq : ∀ (y : Fin n → Bool) (c : Bool),
            Function.update (fun i => if A i = true ∧ i.val < j.val then u i else f (eX (y, rest) i)) j c =
              Function.update base_rest j c := by
          intro y c; funext i
          by_cases hij : i = j
          · subst hij; simp
          · simp [base_rest, hupd_eq y, hij]
        let α : ℝ :=
          (boolToSignFun g (Function.update base_rest j true) -
           boolToSignFun g (Function.update base_rest j false)) / 2
        have hα_abs : |α| ≤ 1 := by
          dsimp only [α]
          rcases boolToSignFun_isSignValued g (Function.update base_rest j true) with h1 | h1 <;>
            rcases boolToSignFun_isSignValued g (Function.update base_rest j false) with h2 | h2 <;>
            rw [h1, h2] <;> norm_num
        let Wrest : ℝ := ∏ i : {i : Fin k // i ≠ j},
          ((2 : ℝ) ^ n)⁻¹ * coordWeight μ (A i.1) (rest i)
        have hWrest_nn : 0 ≤ Wrest := by
          refine Finset.prod_nonneg fun i _ => mul_nonneg (by positivity) ?_
          unfold coordWeight
          split_ifs
          · exact (hμ.2.2.1 (rest i)).1
          · linarith [(hμ.2.2.1 (rest i)).2]
        have htw_factor : ∀ y : Fin n → Bool,
            tupleWeight μ A (eX (y, rest)) = Wrest * (((2 : ℝ) ^ n)⁻¹ * μ y) := by
          intro y
          unfold tupleWeight
          have hpow : (((2 : ℝ) ^ n)⁻¹) ^ k =
              ((2 : ℝ) ^ n)⁻¹ * ∏ _i : {i : Fin k // i ≠ j}, ((2 : ℝ) ^ n)⁻¹ := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
              Fintype.card_fin, Fintype.card_unique]
            have hk : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
            have : 1 + (k - 1) = k := by omega
            conv_lhs => rw [← this, pow_add, pow_one]
          have hprod_split :
              (∏ i : Fin k, coordWeight μ (A i) (eX (y, rest) i)) =
                coordWeight μ (A j) y *
                  ∏ i : {i : Fin k // i ≠ j}, coordWeight μ (A i.1) (rest i) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            have hj_eq : eX (y, rest) j = y := by simp [eX, splitCoordEquiv]
            rw [hj_eq]
            congr 1
            refine Finset.prod_bij (fun (i : Fin k) (hi : i ∈ Finset.univ.erase j) =>
              (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : Fin k // i ≠ j})) ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_univ _
            · intro i1 _ i2 _ h; exact congrArg Subtype.val h
            · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
            · intro i hi
              have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [eX, splitCoordEquiv, hne]
          rw [hpow, hprod_split]
          dsimp only [Wrest]
          rw [Finset.prod_mul_distrib]
          unfold coordWeight
          simp only [hAj, ↓reduceIte]
          ring
        let C' : B2Circuit := fixOtherBlocksB2 C j xs0
        have hC'_wf : C'.WellFormed := fixOtherBlocksB2_wellFormed hC_wf hC_vc j xs0
        have hC'_vc : C'.varCount = n := fixOtherBlocksB2_varCount hC_vc j xs0
        have hC'_sz : C'.size ≤ s := Nat.le_trans (fixOtherBlocksB2_size_le C j xs0) hC_sz
        have hsum_rew :
            (∑ y : Fin n → Bool,
              tupleWeight μ A (eX (y, rest)) * bitToSign (evalB2Vec C (concatVecs (eX (y, rest)))) *
                (((boolToSignFun g (Function.update
                    (fun i => if A i = true ∧ i.val < j.val then u i else f (eX (y, rest) i))
                    j true) -
                  boolToSignFun g (Function.update
                    (fun i => if A i = true ∧ i.val < j.val then u i else f (eX (y, rest) i))
                    j false)) / 2) *
                  bitToSign (f (eX (y, rest) j)))) =
            (Wrest * α) * uniformExpect (fun y => μ y * bitToSign (evalB2Vec C' y) * bitToSign (f y)) := by
          unfold uniformExpect
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [htw_factor y, hbase_eq y true, hbase_eq y false, hupd_eq y,
            ← fixOtherBlocksB2_eval hC_wf hC_vc j xs0 y]
          have hyj : Function.update xs0 j y j = y := Function.update_self j y xs0
          rw [hyj]
          dsimp only [C', α]
          ring
        rw [hsum_rew, abs_mul, abs_mul, abs_of_nonneg hWrest_nn]
        have hhc := hμ.2.2.2.2 C' hC'_wf hC'_vc hC'_sz
        have h1 : |α| * |uniformExpect (fun y => μ y * bitToSign (evalB2Vec C' y) * bitToSign (f y))| ≤
            1 * (2 * ε * p) :=
          mul_le_mul hα_abs hhc (abs_nonneg _) zero_le_one
        calc
          Wrest * |α| * |uniformExpect (fun y => μ y * bitToSign (evalB2Vec C' y) * bitToSign (f y))|
              = Wrest * (|α| * |uniformExpect (fun y => μ y * bitToSign (evalB2Vec C' y) * bitToSign (f y))|) := by ring
          _ ≤ Wrest * (2 * ε * p) := mul_le_mul_of_nonneg_left (by linarith) hWrest_nn
      refine le_trans (Finset.sum_le_sum fun rest _ => hbound_rest rest) ?_
      rw [← Finset.sum_mul]
      have hsum_W :
          (∑ rest : {i : Fin k // i ≠ j} → Fin n → Bool,
            ∏ i : {i : Fin k // i ≠ j}, ((2 : ℝ) ^ n)⁻¹ * coordWeight μ (A i.1) (rest i)) * p =
          restrictProb p A := by
        rw [← Fintype.prod_sum
          (fun (i : {i : Fin k // i ≠ j}) (x : Fin n → Bool) =>
            ((2 : ℝ) ^ n)⁻¹ * coordWeight μ (A i.1) x)]
        have hcoord : ∀ i : {i : Fin k // i ≠ j},
            ∑ x : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * coordWeight μ (A i.1) x =
              if A i.1 = true then p else 1 - p := by
          intro i
          rw [← Finset.mul_sum]
          change uniformExpect (coordWeight μ (A i.1)) = _
          unfold coordWeight
          cases A i.1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [uniformExpect_sub, uniformExpect_const, hμ.2.2.2.1]
          · simp only [↓reduceIte, hμ.2.2.2.1]
        simp_rw [hcoord]
        unfold restrictProb
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [hAj, ↓reduceIte]
        rw [mul_comm]
        congr 1
        symm
        refine Finset.prod_bij (fun (i : Fin k) (hi : i ∈ Finset.univ.erase j) =>
          (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : Fin k // i ≠ j})) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro i1 _ i2 _ h; exact congrArg Subtype.val h
        · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
        · intro i _; rfl
      exact le_of_eq (by
        calc
          (∑ rest : {i : Fin k // i ≠ j} → Fin n → Bool,
            ∏ i : {i : Fin k // i ≠ j}, ((2 : ℝ) ^ n)⁻¹ * coordWeight μ (A i.1) (rest i)) *
              (2 * ε * p)
              = 2 * ε * ((∑ rest : {i : Fin k // i ≠ j} → Fin n → Bool,
                  ∏ i : {i : Fin k // i ≠ j}, ((2 : ℝ) ^ n)⁻¹ * coordWeight μ (A i.1) (rest i)) * p) := by
                  ring
          _ = 2 * ε * restrictProb p A := by rw [hsum_W])
    simpa only [uniformExpect_const] using hconst_le
  · simp only [hAj]
    have heq : hybridCorr μ f g C A j.val = hybridCorr μ f g C A (j.val + 1) := by
      unfold hybridCorr
      refine Finset.sum_congr rfl fun xs _ => ?_
      congr 1; congr 1; funext u; congr 1; funext i
      by_cases hij : i = j
      · subst hij; simp [hAj]
      · have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hiff : i.val < j.val + 1 ↔ i.val < j.val := by omega
        simp [hiff]
    rw [heq, sub_self, abs_zero]
    simp

/-- Telescoping all `k` hybrid steps for fixed mask `A`:
`|hybridCorr ... 0 - hybridCorr ... k| ≤ ∑_{j : Fin k} (if A j then 2 * ε * restrictProb p A else 0)`. -/
theorem hybridCorr_telescope {k n s : Nat} {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℝ} {p ε : ℝ} (hμ : IsRealHardcoreMeasure f μ s p ε)
    (g : (Fin k → Bool) → Bool) {C : B2Circuit}
    (hC_wf : C.WellFormed) (hC_vc : C.varCount = k * n) (hC_sz : C.size ≤ s)
    (A : Fin k → Bool) :
    |hybridCorr μ f g C A 0 - hybridCorr μ f g C A k| ≤
      ∑ j : Fin k, if A j = true then 2 * ε * restrictProb p A else 0 := by
  have haux : ∀ m : Nat, m ≤ k →
      |hybridCorr μ f g C A 0 - hybridCorr μ f g C A m| ≤
        ∑ j : Fin k, if j.val < m ∧ A j = true then 2 * ε * restrictProb p A else 0 := by
    intro m
    induction m with
    | zero =>
        intro _; simp
    | succ m ih =>
        intro hm
        have hstep := hybridCorr_step_bound hμ g hC_wf hC_vc hC_sz A ⟨m, hm⟩
        have hprev := ih (Nat.le_of_lt hm)
        have htri : |hybridCorr μ f g C A 0 - hybridCorr μ f g C A (m + 1)| ≤
            |hybridCorr μ f g C A 0 - hybridCorr μ f g C A m| +
            |hybridCorr μ f g C A m - hybridCorr μ f g C A (m + 1)| := by
          have := abs_add_le (hybridCorr μ f g C A 0 - hybridCorr μ f g C A m)
            (hybridCorr μ f g C A m - hybridCorr μ f g C A (m + 1))
          simpa using this
        have hsum_add :
            (∑ j : Fin k, if j.val < m ∧ A j = true then 2 * ε * restrictProb p A else 0) +
              (if A ⟨m, hm⟩ = true then 2 * ε * restrictProb p A else 0) =
            ∑ j : Fin k, if j.val < m + 1 ∧ A j = true then 2 * ε * restrictProb p A else 0 := by
          have hsingle :
              (if A ⟨m, hm⟩ = true then 2 * ε * restrictProb p A else 0) =
                ∑ j : Fin k, if j = ⟨m, hm⟩ then
                  (if A j = true then 2 * ε * restrictProb p A else 0) else 0 := by
            simp
          rw [hsingle, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = ⟨m, hm⟩
          · subst hj; simp
          · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
            have hiff : j.val < m + 1 ↔ j.val < m := by omega
            simp [hj, hiff]
        linarith
  have hfull := haux k (le_refl k)
  simpa [Fin.isLt] using hfull

/-- Non-hardcore (`1 - μ`) bit weight `wE b = 𝔼_x[(1 - μ x) · 1_{f x = b}]`. -/
noncomputable def easyBitWeight {n : Nat} (μ : (Fin n → Bool) → ℝ)
    (f : (Fin n → Bool) → Bool) (b : Bool) : ℝ :=
  uniformExpect (fun x => (1 - μ x) * if f x = b then (1 : ℝ) else 0)

/-- `easyBitWeight` sums over `b ∈ Bool` to `1 - p`. -/
theorem easyBitWeight_sum {n : Nat} {μ : (Fin n → Bool) → ℝ} {p : ℝ}
    (hmean : uniformExpect μ = p) (f : (Fin n → Bool) → Bool) :
    easyBitWeight μ f false + easyBitWeight μ f true = 1 - p := by
  unfold easyBitWeight
  rw [← uniformExpect_add]
  have h1 : (fun x : Fin n → Bool =>
      (1 - μ x) * (if f x = false then (1 : ℝ) else 0) +
      (1 - μ x) * (if f x = true then (1 : ℝ) else 0)) =
      fun x => 1 - μ x := by
    funext x; cases f x <;> simp
  rw [h1, uniformExpect_sub, uniformExpect_const, hmean]

/-- Distance of `easyBitWeight μ f b` from `(1 - p) / 2` is bounded by `funcBias f + p * ε`. -/
theorem abs_easyBitWeight_sub_half {n s : Nat} {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℝ} {p ε : ℝ} (hμ : IsRealHardcoreMeasure f μ s p ε) (b : Bool) :
    |easyBitWeight μ f b - (1 - p) / 2| ≤ funcBias f + p * ε := by
  have hsum := easyBitWeight_sum hμ.2.2.2.1 f
  have hdiff : easyBitWeight μ f true - easyBitWeight μ f false =
      uniformExpect (boolToSignFun f) - uniformExpect (fun x => μ x * bitToSign (f x)) := by
    unfold easyBitWeight
    rw [← uniformExpect_sub, ← uniformExpect_sub]
    congr 1; funext x
    unfold boolToSignFun bitToSign
    cases f x
    · simp; ring
    · simp
  have hdev : |easyBitWeight μ f b - (1 - p) / 2| =
      |easyBitWeight μ f true - easyBitWeight μ f false| / 2 := by
    cases b
    · have : easyBitWeight μ f false - (1 - p) / 2 =
          -(easyBitWeight μ f true - easyBitWeight μ f false) / 2 := by linarith
      rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · have : easyBitWeight μ f true - (1 - p) / 2 =
          (easyBitWeight μ f true - easyBitWeight μ f false) / 2 := by linarith
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hdev, hdiff]
  have htri : |uniformExpect (boolToSignFun f) - uniformExpect (fun x => μ x * bitToSign (f x))| ≤
      |uniformExpect (boolToSignFun f)| + |uniformExpect (fun x => μ x * bitToSign (f x))| :=
    abs_sub _ _
  have hbias := hμ.abs_bias_le
  unfold funcBias
  linarith

/-- Grouping `tupleWeight μ A` expectation of `h (fun i => f (xs i))` into a product over `z : Fin k → Bool`. -/
theorem sum_tupleWeight_pushforward {k n : Nat} (μ : (Fin n → Bool) → ℝ)
    (f : (Fin n → Bool) → Bool)
    (A : Fin k → Bool) (h : (Fin k → Bool) → ℝ) :
    ∑ xs : Fin k → Fin n → Bool, tupleWeight μ A xs * h (fun i => f (xs i)) =
      ∑ z : Fin k → Bool,
        (∏ i : Fin k, if A i = true then
          uniformExpect (fun x => μ x * if f x = z i then (1 : ℝ) else 0)
        else easyBitWeight μ f (z i)) * h z := by
  have hdecomp : ∀ xs : Fin k → Fin n → Bool,
      h (fun i => f (xs i)) =
        ∑ z : Fin k → Bool, h z * ∏ i : Fin k, if f (xs i) = z i then (1 : ℝ) else 0 := by
    intro xs
    have hterm : ∀ z : Fin k → Bool,
        (∏ i : Fin k, if f (xs i) = z i then (1 : ℝ) else 0) =
          if z = fun i => f (xs i) then 1 else 0 := by
      intro z
      by_cases hz : z = fun i => f (xs i)
      · subst hz; simp
      · simp only [hz, ↓reduceIte]
        have hex : ∃ i, f (xs i) ≠ z i := by
          by_contra hall; push Not at hall; exact hz (funext fun i => (hall i).symm)
        rcases hex with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp_rw [hterm]; simp
  calc
    ∑ xs : Fin k → Fin n → Bool, tupleWeight μ A xs * h (fun i => f (xs i))
        = ∑ xs : Fin k → Fin n → Bool, ∑ z : Fin k → Bool,
            h z * (tupleWeight μ A xs * ∏ i : Fin k, if f (xs i) = z i then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun xs _ => ?_
            rw [hdecomp xs, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ z : Fin k → Bool,
          (∑ xs : Fin k → Fin n → Bool,
            tupleWeight μ A xs * ∏ i : Fin k, if f (xs i) = z i then (1 : ℝ) else 0) * h z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.mul_sum, mul_comm]
    _ = ∑ z : Fin k → Bool,
          (∏ i : Fin k, if A i = true then
            uniformExpect (fun x => μ x * if f x = z i then (1 : ℝ) else 0)
          else easyBitWeight μ f (z i)) * h z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            congr 1
            rw [sum_tupleWeight_prod μ A (fun i x => if f x = z i then (1 : ℝ) else 0)]
            refine Finset.prod_congr rfl fun i _ => ?_
            unfold coordWeight easyBitWeight
            cases A i <;> simp

/-- A function `h : (Fin k → Bool) → ℝ` is invariant under changing coordinates where `A i = true`
(satisfied by `z ↦ |restrictedMean g A z|`). -/
def IndependentOfMask {k : Nat} (A : Fin k → Bool) (h : (Fin k → Bool) → ℝ) : Prop :=
  ∀ z₁ z₂ : Fin k → Bool, (∀ i : Fin k, A i = false → z₁ i = z₂ i) → h z₁ = h z₂

/-- `z ↦ |restrictedMean f A z|` depends only on coordinates where `A i = false`. -/
theorem abs_restrictedMean_independentOfMask {k : Nat} (f : (Fin k → Bool) → ℝ)
    (A : Fin k → Bool) :
    IndependentOfMask A (fun z => |restrictedMean f A z|) := by
  intro z₁ z₂ hz
  refine congrArg abs ?_
  unfold restrictedMean blend
  congr 1; funext u; congr 1; funext i
  cases hAi : A i
  · simp [hz i hAi]
  · simp

/-- Replacing `easyBitWeight μ f` by the uniform easy weight `(1 - p) / 2` on coordinates where
`A i = false` (for any mask-independent `h` taking values in `[0, 1]`): zero division by `1 - p`. -/
theorem pushforward_vs_uniform_bound {k n s : Nat} {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℝ} {p ε : ℝ} (hμ : IsRealHardcoreMeasure f μ s p ε)
    (A : Fin k → Bool) {h : (Fin k → Bool) → ℝ}
    (hh_ind : IndependentOfMask A h) (hh_bds : ∀ z, 0 ≤ h z ∧ h z ≤ 1) :
    ∑ xs : Fin k → Fin n → Bool, tupleWeight μ A xs * h (fun i => f (xs i)) ≤
      restrictProb p A * uniformExpect h +
        (∑ j : Fin k,
          if A j = false then
            (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
          else 0) := by
  let wH : Bool → ℝ := fun b => uniformExpect (fun x => μ x * if f x = b then (1 : ℝ) else 0)
  have hwH_sum : wH false + wH true = p := by
    dsimp only [wH]; rw [← uniformExpect_add]
    have h1 : (fun x => μ x * (if f x = false then (1 : ℝ) else 0) +
        μ x * (if f x = true then (1 : ℝ) else 0)) = μ := by
      funext x; cases f x <;> simp
    rw [h1, hμ.2.2.2.1]
  have hwE_nn : ∀ b : Bool, 0 ≤ easyBitWeight μ f b := fun b =>
    uniformExpect_nonneg fun x => mul_nonneg (by linarith [(hμ.2.2.1 x).2]) (by split_ifs <;> norm_num)
  have hwE_sum : easyBitWeight μ f false + easyBitWeight μ f true = 1 - p :=
    easyBitWeight_sum hμ.2.2.2.1 f
  -- First replace `wH (z i)` by `p / 2` on coordinates where `A i = true` (exact equality by `hh_ind`!)
  let W : Nat → (Fin k → Bool) → ℝ := fun m z =>
    ∏ i : Fin k,
      if A i = true then p / 2
      else if i.val < m then (1 - p) / 2
      else easyBitWeight μ f (z i)
  have hstart :
      ∑ xs : Fin k → Fin n → Bool, tupleWeight μ A xs * h (fun i => f (xs i)) =
        ∑ z : Fin k → Bool, W 0 z * h z := by
    rw [sum_tupleWeight_pushforward μ f A h]
    -- Both `wH` and `fun _ => p / 2` have the exact same marginal sum `p` on each `A i = true` coordinate!
    have hrep : ∀ m : Nat, m ≤ k →
        (∑ z : Fin k → Bool,
          (∏ i : Fin k, if A i = true then (if i.val < m then p / 2 else wH (z i))
            else easyBitWeight μ f (z i)) * h z) =
        ∑ z : Fin k → Bool,
          (∏ i : Fin k, if A i = true then wH (z i) else easyBitWeight μ f (z i)) * h z := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          rw [← ih (Nat.le_of_lt hm)]
          let j : Fin k := ⟨m, hm⟩
          by_cases hAj : A j = true
          · let eZ := splitCoordEquiv (α := Bool) j
            conv_lhs => rw [← Equiv.sum_comp eZ, Fintype.sum_prod_type, Finset.sum_comm]
            conv_rhs => rw [← Equiv.sum_comp eZ, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun rest _ => ?_
            have hinv : h (eZ (true, rest)) = h (eZ (false, rest)) := by
              apply hh_ind
              intro i hAi
              have hij : i ≠ j := fun heq => by subst heq; rw [hAj] at hAi; cases hAi
              simp [eZ, splitCoordEquiv, hij]
            simp only [Fintype.sum_bool, hinv]
            have hprod_split : ∀ (f_coord : Fin k → Bool → ℝ) (b : Bool),
                (∏ i : Fin k, f_coord i (eZ (b, rest) i)) =
                  f_coord j b * ∏ i ∈ Finset.univ.erase j, f_coord i (eZ (false, rest) i) := by
              intro f_coord b
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
              have hj_eq : eZ (b, rest) j = b := by simp [eZ, splitCoordEquiv]
              rw [hj_eq]
              congr 1
              refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [eZ, splitCoordEquiv, hne]
            have hlhs := fun b => hprod_split (fun i c => if A i = true then
              (if i.val < m + 1 then p / 2 else wH c) else easyBitWeight μ f c) b
            have hrhs := fun b => hprod_split (fun i c => if A i = true then
              (if i.val < m then p / 2 else wH c) else easyBitWeight μ f c) b
            rw [hlhs true, hlhs false, hrhs true, hrhs false]
            have hrest_eq :
                (∏ i ∈ Finset.univ.erase j,
                  if A i = true then (if i.val < m + 1 then p / 2 else wH (eZ (false, rest) i))
                  else easyBitWeight μ f (eZ (false, rest) i)) =
                ∏ i ∈ Finset.univ.erase j,
                  if A i = true then (if i.val < m then p / 2 else wH (eZ (false, rest) i))
                  else easyBitWeight μ f (eZ (false, rest) i) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i.val ≠ m := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have hiff : i.val < m + 1 ↔ i.val < m := by omega
              simp [hiff]
            rw [hrest_eq]
            simp only [hAj, ↓reduceIte, j, lt_add_iff_pos_right, zero_lt_one, lt_self_iff_false]
            set R := (∏ i ∈ Finset.univ.erase ⟨m, hm⟩,
              if A i = true then (if i.val < m then p / 2 else wH (eZ (false, rest) i))
              else easyBitWeight μ f (eZ (false, rest) i)) * h (eZ (false, rest))
            calc
              p / 2 * _ * h (eZ (false, rest)) + p / 2 * _ * h (eZ (false, rest))
                  = (p / 2 + p / 2) * R := by dsimp only [R]; ring
              _ = (wH true + wH false) * R := by rw [add_comm (wH true), hwH_sum]; ring
              _ = wH true * _ * h (eZ (false, rest)) + wH false * _ * h (eZ (false, rest)) := by
                  dsimp only [R]; ring
          · refine Finset.sum_congr rfl fun z _ => ?_
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            by_cases hij : i = j
            · subst hij; simp [hAj]
            · have hne : i.val ≠ m := fun h => hij (Fin.ext h)
              have hiff : i.val < m + 1 ↔ i.val < m := by omega
              simp [hiff]
    have hfull := hrep k (le_refl k)
    rw [← hfull]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    dsimp only [W]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.isLt]
  have hend : ∑ z : Fin k → Bool, W k z * h z = restrictProb p A * uniformExpect h := by
    have hWk : ∀ z : Fin k → Bool, W k z = ((2 : ℝ) ^ k)⁻¹ * restrictProb p A := by
      intro z
      dsimp only [W]
      unfold restrictProb
      have hrew : (∏ i : Fin k, if A i = true then p / 2 else if i.val < k then (1 - p) / 2
            else easyBitWeight μ f (z i)) =
          ∏ i : Fin k, ((2 : ℝ)⁻¹ * (if A i = true then p else 1 - p)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [i.isLt, ↓reduceIte]
        cases A i <;> simp <;> ring
      rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow]
    simp_rw [hWk]
    unfold uniformExpect
    rw [← Finset.mul_sum]
    ring
  rw [hstart, ← hend]
  -- Telescope `W 0 → W k` one coordinate at a time!
  have hstep : ∀ (j : Fin k),
      (∑ z : Fin k → Bool, W j.val z * h z) - (∑ z : Fin k → Bool, W (j.val + 1) z * h z) ≤
        if A j = false then
          (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
        else 0 := by
    intro j
    by_cases hAj : A j = false
    · simp only [hAj, ↓reduceIte]
      let eZ := splitCoordEquiv (α := Bool) j
      have hlhs_swap :
          (∑ z : Fin k → Bool, W j.val z * h z) =
            ∑ rest : {i : Fin k // i ≠ j} → Bool, ∑ b : Bool, W j.val (eZ (b, rest)) * h (eZ (b, rest)) := by
        rw [← Equiv.sum_comp eZ, Fintype.sum_prod_type, Finset.sum_comm]
      have hrhs_swap :
          (∑ z : Fin k → Bool, W (j.val + 1) z * h z) =
            ∑ rest : {i : Fin k // i ≠ j} → Bool,
              ∑ b : Bool, W (j.val + 1) (eZ (b, rest)) * h (eZ (b, rest)) := by
        rw [← Equiv.sum_comp eZ, Fintype.sum_prod_type, Finset.sum_comm]
      rw [hlhs_swap, hrhs_swap, ← Finset.sum_sub_distrib]
      have hterm_le : ∀ rest : {i : Fin k // i ≠ j} → Bool,
          (∑ b : Bool, W j.val (eZ (b, rest)) * h (eZ (b, rest))) -
          (∑ b : Bool, W (j.val + 1) (eZ (b, rest)) * h (eZ (b, rest))) ≤
          (∏ i ∈ Finset.univ.erase j,
            if A i = true then p / 2
            else if i.val < j.val then (1 - p) / 2
            else easyBitWeight μ f (eZ (false, rest) i)) * (funcBias f + p * ε) := by
        intro rest
        let P : ℝ := ∏ i ∈ Finset.univ.erase j,
          if A i = true then p / 2
          else if i.val < j.val then (1 - p) / 2
          else easyBitWeight μ f (eZ (false, rest) i)
        have hP_nn : 0 ≤ P := by
          refine Finset.prod_nonneg fun i _ => ?_
          split_ifs
          · linarith [hμ.1]
          · linarith [hμ.2.1]
          · exact hwE_nn _
        have hW0 : ∀ b : Bool, W j.val (eZ (b, rest)) = easyBitWeight μ f b * P := by
          intro b
          dsimp only [W, P]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hj_eq : eZ (b, rest) j = b := by simp [eZ, splitCoordEquiv]
          simp only [hAj, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false, hj_eq]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [eZ, splitCoordEquiv, hne]
        have hW1 : ∀ b : Bool, W (j.val + 1) (eZ (b, rest)) = ((1 - p) / 2) * P := by
          intro b
          dsimp only [W, P]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [hAj, Bool.false_eq_true, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
          have hiff : i.val < j.val + 1 ↔ i.val < j.val := by omega
          simp [eZ, splitCoordEquiv, hne, hiff]
        simp only [Fintype.sum_bool, hW0, hW1]
        have hdiff_eq :
            (easyBitWeight μ f true * P * h (eZ (true, rest)) +
             easyBitWeight μ f false * P * h (eZ (false, rest))) -
            ((1 - p) / 2 * P * h (eZ (true, rest)) +
             (1 - p) / 2 * P * h (eZ (false, rest))) =
            P * ((easyBitWeight μ f true - (1 - p) / 2) *
              (h (eZ (true, rest)) - h (eZ (false, rest)))) := by
          have hf_sub : easyBitWeight μ f false - (1 - p) / 2 =
              -(easyBitWeight μ f true - (1 - p) / 2) := by linarith
          calc
            (easyBitWeight μ f true * P * h (eZ (true, rest)) +
             easyBitWeight μ f false * P * h (eZ (false, rest))) -
            ((1 - p) / 2 * P * h (eZ (true, rest)) +
             (1 - p) / 2 * P * h (eZ (false, rest)))
                = P * ((easyBitWeight μ f true - (1 - p) / 2) * h (eZ (true, rest)) +
                    (easyBitWeight μ f false - (1 - p) / 2) * h (eZ (false, rest))) := by ring
            _ = P * ((easyBitWeight μ f true - (1 - p) / 2) *
                  (h (eZ (true, rest)) - h (eZ (false, rest)))) := by rw [hf_sub]; ring
        rw [hdiff_eq]
        refine mul_le_mul_of_nonneg_left ?_ hP_nn
        have hhd : |h (eZ (true, rest)) - h (eZ (false, rest))| ≤ 1 := by
          have ht := hh_bds (eZ (true, rest))
          have hf := hh_bds (eZ (false, rest))
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hdev := abs_easyBitWeight_sub_half hμ true
        calc
          (easyBitWeight μ f true - (1 - p) / 2) * (h (eZ (true, rest)) - h (eZ (false, rest)))
              ≤ |(easyBitWeight μ f true - (1 - p) / 2) * (h (eZ (true, rest)) - h (eZ (false, rest)))| :=
                le_abs_self _
          _ = |easyBitWeight μ f true - (1 - p) / 2| * |h (eZ (true, rest)) - h (eZ (false, rest))| :=
                abs_mul _ _
          _ ≤ (funcBias f + p * ε) * 1 :=
                mul_le_mul hdev hhd (abs_nonneg _) (le_trans (abs_nonneg _) hdev)
          _ = funcBias f + p * ε := mul_one _
      refine le_trans (Finset.sum_le_sum fun rest _ => hterm_le rest) ?_
      rw [← Finset.sum_mul]
      have hsum_P :
          (∑ rest : {i : Fin k // i ≠ j} → Bool,
            ∏ i ∈ Finset.univ.erase j,
              if A i = true then p / 2
              else if i.val < j.val then (1 - p) / 2
              else easyBitWeight μ f (eZ (false, rest) i)) =
          ∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p := by
        have hrew : ∀ rest : {i : Fin k // i ≠ j} → Bool,
            (∏ i ∈ Finset.univ.erase j,
              if A i = true then p / 2
              else if i.val < j.val then (1 - p) / 2
              else easyBitWeight μ f (eZ (false, rest) i)) =
            ∏ i : {i : Fin k // i ≠ j},
              if A i.1 = true then p / 2
              else if i.1.val < j.val then (1 - p) / 2
              else easyBitWeight μ f (rest i) := by
          intro rest
          refine Finset.prod_bij (fun (i : Fin k) (hi : i ∈ Finset.univ.erase j) =>
            (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : Fin k // i ≠ j})) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_univ _
          · intro i1 _ i2 _ h; exact congrArg Subtype.val h
          · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
          · intro i hi
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [eZ, splitCoordEquiv, hne]
        simp_rw [hrew]
        rw [← Fintype.prod_sum
          (fun (i : {i : Fin k // i ≠ j}) (b : Bool) =>
            if A i.1 = true then p / 2
            else if i.1.val < j.val then (1 - p) / 2
            else easyBitWeight μ f b)]
        have hcoord : ∀ i : {i : Fin k // i ≠ j},
            (∑ b : Bool,
              if A i.1 = true then p / 2
              else if i.1.val < j.val then (1 - p) / 2
              else easyBitWeight μ f b) =
            if A i.1 = true then p else 1 - p := by
          intro i
          cases hAi : A i.1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : i.1.val < j.val
            · simp only [hlt, ↓reduceIte, Fintype.sum_bool]; ring
            · simp only [hlt, ↓reduceIte, Fintype.sum_bool]; linarith [hwE_sum]
          · simp only [↓reduceIte, Fintype.sum_bool]; ring
        simp_rw [hcoord]
        symm
        refine Finset.prod_bij (fun (i : Fin k) (hi : i ∈ Finset.univ.erase j) =>
          (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : Fin k // i ≠ j})) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro i1 _ i2 _ h; exact congrArg Subtype.val h
        · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
        · intro i _; rfl
      rw [hsum_P]
    · simp only [hAj]
      have hAj_t : A j = true := by cases h : A j <;> simp_all
      have heq : W j.val = W (j.val + 1) := by
        funext z
        dsimp only [W]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp [hAj_t]
        · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hiff : i.val < j.val + 1 ↔ i.val < j.val := by omega
          simp [hiff]
      rw [heq, sub_self]
      simp
  have htele : ∀ m : Nat, m ≤ k →
      (∑ z : Fin k → Bool, W 0 z * h z) - (∑ z : Fin k → Bool, W m z * h z) ≤
        ∑ j : Fin k,
          if j.val < m ∧ A j = false then
            (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
          else 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have h1 := ih (Nat.le_of_lt hm)
        have h2 := hstep ⟨m, hm⟩
        have hsum_add :
            (∑ j : Fin k, if j.val < m ∧ A j = false then
              (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
              else 0) +
            (if A ⟨m, hm⟩ = false then
              (∏ l ∈ Finset.univ.erase ⟨m, hm⟩, if A l = true then p else 1 - p) * (funcBias f + p * ε)
              else 0) =
            ∑ j : Fin k, if j.val < m + 1 ∧ A j = false then
              (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
              else 0 := by
          have hsingle :
              (if A ⟨m, hm⟩ = false then
                (∏ l ∈ Finset.univ.erase ⟨m, hm⟩, if A l = true then p else 1 - p) * (funcBias f + p * ε)
                else 0) =
              ∑ j : Fin k, if j = ⟨m, hm⟩ then
                (if A j = false then
                  (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
                  else 0) else 0 := by simp
          rw [hsingle, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = ⟨m, hm⟩
          · subst hj; simp
          · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
            have hiff : j.val < m + 1 ↔ j.val < m := by omega
            simp [hj, hiff]
        linarith
  have hfull := htele k (le_refl k)
  simp only [Fin.isLt, true_and] at hfull
  linarith

/-- Sum over masks `A` of `if A j = true then restrictProb p A else 0` equals `p`. -/
theorem sum_restrictProb_coord_true {k : Nat} (p : ℝ) (j : Fin k) :
    ∑ A : Fin k → Bool, (if A j = true then restrictProb p A else 0) = p := by
  let eA := splitCoordEquiv (α := Bool) j
  rw [← Equiv.sum_comp eA, Fintype.sum_prod_type, Fintype.sum_bool]
  have h0 : ∀ rest : {i : Fin k // i ≠ j} → Bool,
      (if eA (false, rest) j = true then restrictProb p (eA (false, rest)) else 0) = 0 := by
    intro rest; simp [eA, splitCoordEquiv]
  have h1 : ∀ rest : {i : Fin k // i ≠ j} → Bool,
      (if eA (true, rest) j = true then restrictProb p (eA (true, rest)) else 0) =
        p * ∏ i : {i : Fin k // i ≠ j}, if rest i = true then p else 1 - p := by
    intro rest
    have hj_eq : eA (true, rest) j = true := by simp [eA, splitCoordEquiv]
    simp only [hj_eq, ↓reduceIte]
    unfold restrictProb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hj_eq]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_bij (fun (i : Fin k) (hi : i ∈ Finset.univ.erase j) =>
      (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : Fin k // i ≠ j})) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i1 _ i2 _ h; exact congrArg Subtype.val h
    · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
    · intro i hi
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [eA, splitCoordEquiv, hne]
  simp_rw [h0, h1]
  simp only [Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  rw [← Fintype.prod_sum
    (fun (_ : {i : Fin k // i ≠ j}) (b : Bool) => if b = true then p else 1 - p)]
  simp

/-- Sum over masks `A` with `A j = false` of the product over `l ≠ j` equals `1`. -/
theorem sum_restrictProb_erase_coord_false {k : Nat} (p : ℝ) (j : Fin k) :
    ∑ A : Fin k → Bool,
      (if A j = false then ∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p else 0) = 1 := by
  let eA := splitCoordEquiv (α := Bool) j
  rw [← Equiv.sum_comp eA, Fintype.sum_prod_type, Fintype.sum_bool]
  have h1 : ∀ rest : {i : Fin k // i ≠ j} → Bool,
      (if eA (true, rest) j = false then
        ∏ l ∈ Finset.univ.erase j, if eA (true, rest) l = true then p else 1 - p else 0) = 0 := by
    intro rest; simp [eA, splitCoordEquiv]
  have h0 : ∀ rest : {i : Fin k // i ≠ j} → Bool,
      (if eA (false, rest) j = false then
        ∏ l ∈ Finset.univ.erase j, if eA (false, rest) l = true then p else 1 - p else 0) =
      ∏ i : {i : Fin k // i ≠ j}, if rest i = true then p else 1 - p := by
    intro rest
    have hj_eq : eA (false, rest) j = false := by simp [eA, splitCoordEquiv]
    simp only [hj_eq, ↓reduceIte]
    refine Finset.prod_bij (fun (i : Fin k) (hi : i ∈ Finset.univ.erase j) =>
      (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : Fin k // i ≠ j})) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i1 _ i2 _ h; exact congrArg Subtype.val h
    · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
    · intro i hi
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [eA, splitCoordEquiv, hne]
  simp_rw [h1, h0]
  simp only [Finset.sum_const_zero, zero_add]
  rw [← Fintype.prod_sum
    (fun (_ : {i : Fin k // i ≠ j}) (b : Bool) => if b = true then p else 1 - p)]
  simp

/-- **O'Donnell's Generic Direct-Product Correlation Bound (`od04_direct_product_corr_bound`):**
Given any combiner `g : (Fin k → Bool) → Bool`, any `f` admitting a `p`-dense `(s, ε)`-hardcore
measure `μ`, and any well-formed `(k * n)`-input `B2Circuit` `C` of size `≤ s`:
`𝔼_xs[C_±(xs) · (g ∘ f^k)_±(xs)] ≤ ExpBias_p(g) + 3 k p ε + k · funcBias(f)`. -/
theorem od04_direct_product_corr_bound {k n s : Nat}
    (g : (Fin k → Bool) → Bool) {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℝ} {p ε : ℝ} (hμ : IsRealHardcoreMeasure f μ s p ε)
    {C : B2Circuit} (hC_wf : C.WellFormed) (hC_vc : C.varCount = k * n) (hC_sz : C.size ≤ s) :
    (((2 : ℝ) ^ n)⁻¹) ^ k *
      (∑ xs : Fin k → Fin n → Bool,
        bitToSign (evalB2Vec C (concatVecs xs)) * bitToSign (directProdComp g f xs)) ≤
      expBias p (boolToSignFun g) + 3 * (k : ℝ) * p * ε + (k : ℝ) * funcBias f := by
  have hsplit :
      (((2 : ℝ) ^ n)⁻¹) ^ k *
        (∑ xs : Fin k → Fin n → Bool,
          bitToSign (evalB2Vec C (concatVecs xs)) * bitToSign (directProdComp g f xs)) =
        ∑ A : Fin k → Bool, hybridCorr μ f g C A 0 := by
    simp_rw [hybridCorr_zero]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xs _ => ?_
    calc
      (((2 : ℝ) ^ n)⁻¹) ^ k *
          (bitToSign (evalB2Vec C (concatVecs xs)) * bitToSign (directProdComp g f xs))
          = (∑ A : Fin k → Bool, tupleWeight μ A xs) *
              (bitToSign (evalB2Vec C (concatVecs xs)) * boolToSignFun g (fun i => f (xs i))) := by
              rw [sum_tupleWeight_masks]; rfl
      _ = ∑ A : Fin k → Bool,
            tupleWeight μ A xs * bitToSign (evalB2Vec C (concatVecs xs)) *
              boolToSignFun g (fun i => f (xs i)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun A _ => by ring
  rw [hsplit]
  have hper_mask : ∀ A : Fin k → Bool,
      hybridCorr μ f g C A 0 ≤
        restrictProb p A * uniformExpect (fun z => |restrictedMean (boolToSignFun g) A z|) +
        (∑ j : Fin k, if A j = true then 2 * ε * restrictProb p A else 0) +
        (∑ j : Fin k, if A j = false then
          (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
          else 0) := by
    intro A
    have htele := hybridCorr_telescope hμ g hC_wf hC_vc hC_sz A
    have h0_le : hybridCorr μ f g C A 0 ≤
        hybridCorr μ f g C A k +
          ∑ j : Fin k, if A j = true then 2 * ε * restrictProb p A else 0 := by
      have h1 := (abs_le.mp htele).2
      linarith
    have hk_le : hybridCorr μ f g C A k ≤
        ∑ xs : Fin k → Fin n → Bool,
          tupleWeight μ A xs * |restrictedMean (boolToSignFun g) A (fun i => f (xs i))| := by
      rw [hybridCorr_full]
      refine Finset.sum_le_sum fun xs _ => ?_
      have htw := tupleWeight_nonneg hμ.2.2.1 A xs
      have hterm :
          tupleWeight μ A xs * bitToSign (evalB2Vec C (concatVecs xs)) *
            restrictedMean (boolToSignFun g) A (fun i => f (xs i)) ≤
          |tupleWeight μ A xs * bitToSign (evalB2Vec C (concatVecs xs)) *
            restrictedMean (boolToSignFun g) A (fun i => f (xs i))| := le_abs_self _
      rw [abs_mul, abs_mul, abs_of_nonneg htw, abs_bitToSign, mul_one] at hterm
      exact hterm
    have hpush := pushforward_vs_uniform_bound hμ A
      (abs_restrictedMean_independentOfMask (boolToSignFun g) A)
      (fun z => ⟨abs_nonneg _, abs_restrictedMean_le_one (boolToSignFun_isSignValued g) A z⟩)
    linarith
  calc
    ∑ A : Fin k → Bool, hybridCorr μ f g C A 0
        ≤ ∑ A : Fin k → Bool,
            (restrictProb p A * uniformExpect (fun z => |restrictedMean (boolToSignFun g) A z|) +
            (∑ j : Fin k, if A j = true then 2 * ε * restrictProb p A else 0) +
            (∑ j : Fin k, if A j = false then
              (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
              else 0)) := Finset.sum_le_sum fun A _ => hper_mask A
    _ = expBias p (boolToSignFun g) +
          (∑ A : Fin k → Bool, ∑ j : Fin k, if A j = true then 2 * ε * restrictProb p A else 0) +
          (∑ A : Fin k → Bool, ∑ j : Fin k, if A j = false then
            (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
            else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          rfl
    _ = expBias p (boolToSignFun g) + 3 * (k : ℝ) * p * ε + (k : ℝ) * funcBias f := by
          have hsum1 :
              (∑ A : Fin k → Bool, ∑ j : Fin k, if A j = true then 2 * ε * restrictProb p A else 0) =
                2 * (k : ℝ) * p * ε := by
            rw [Finset.sum_comm]
            have hinner : ∀ j : Fin k,
                (∑ A : Fin k → Bool, if A j = true then 2 * ε * restrictProb p A else 0) =
                  2 * ε * p := by
              intro j
              have hfac : ∀ A : Fin k → Bool,
                  (if A j = true then 2 * ε * restrictProb p A else 0) =
                    (2 * ε) * (if A j = true then restrictProb p A else 0) := by
                intro A; split_ifs <;> ring
              simp_rw [hfac, ← Finset.mul_sum, sum_restrictProb_coord_true]
            simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          have hsum2 :
              (∑ A : Fin k → Bool, ∑ j : Fin k, if A j = false then
                (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
                else 0) =
                (k : ℝ) * (funcBias f + p * ε) := by
            rw [Finset.sum_comm]
            have hinner : ∀ j : Fin k,
                (∑ A : Fin k → Bool, if A j = false then
                  (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
                  else 0) = funcBias f + p * ε := by
              intro j
              have hfac : ∀ A : Fin k → Bool,
                  (if A j = false then
                    (∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p) * (funcBias f + p * ε)
                    else 0) =
                  (if A j = false then
                    ∏ l ∈ Finset.univ.erase j, if A l = true then p else 1 - p else 0) *
                    (funcBias f + p * ε) := by
                intro A; split_ifs <;> ring
              simp_rw [hfac, ← Finset.sum_mul, sum_restrictProb_erase_coord_false, one_mul]
            simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hsum1, hsum2]; ring

/-- **O'Donnell's Generic Direct-Product Amplification Lemma (`od04_direct_product_amplification`):**
For ANY combining function `g : (Fin k → Bool) → Bool`, ANY `f` admitting a `p`-dense
`(s, ε)`-hardcore measure `μ`, and ANY well-formed `(k * n)`-input `B2Circuit` `C` of size `≤ s`,
the number of inputs on which `C` computes `g ∘ f^k` is at most
`(1/2 + (1/2) ExpBias_p(g) + (3/2) k p ε + (1/2) k funcBias(f)) · (2^n)^k`. -/
theorem od04_direct_product_amplification {k n s : Nat}
    (g : (Fin k → Bool) → Bool) {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℝ} {p ε : ℝ} (hμ : IsRealHardcoreMeasure f μ s p ε)
    {C : B2Circuit} (hC_wf : C.WellFormed) (hC_vc : C.varCount = k * n) (hC_sz : C.size ≤ s) :
    (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
      (1 / 2 + (1 / 2) * expBias p (boolToSignFun g) +
        (3 / 2) * (k : ℝ) * p * ε + (1 / 2) * (k : ℝ) * funcBias f) *
        (((2 ^ n) ^ k : Nat) : ℝ) := by
  have hcorr := od04_direct_product_corr_bound g hμ hC_wf hC_vc hC_sz
  have hpow_pos : (0 : ℝ) < (((2 ^ n) ^ k : Nat) : ℝ) := by positivity
  have hpow_eq : ((((2 ^ n) ^ k : Nat) : ℝ)) = ((2 : ℝ) ^ n) ^ k := by push_cast; rfl
  have hinv_eq : (((2 : ℝ) ^ n)⁻¹) ^ k * ((((2 ^ n) ^ k : Nat) : ℝ)) = 1 := by
    rw [hpow_eq, inv_pow]
    have hne : ((2 : ℝ) ^ n) ^ k ≠ 0 := by positivity
    field_simp [hne]
  have hsum_eq :
      (∑ xs : Fin k → Fin n → Bool,
        bitToSign (evalB2Vec C (concatVecs xs)) * bitToSign (directProdComp g f xs)) =
      2 * (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) -
        (((2 ^ n) ^ k : Nat) : ℝ) := by
    rw [countTuples_cast_real, Finset.mul_sum]
    have hcard : (((2 ^ n) ^ k : Nat) : ℝ) = ∑ _xs : Fin k → Fin n → Bool, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xs _ => ?_
    cases evalB2Vec C (concatVecs xs) <;> cases directProdComp g f xs <;> simp [bitToSign] <;> norm_num
  have hmul := mul_le_mul_of_nonneg_right hcorr (le_of_lt hpow_pos)
  have hlhs :
      (((2 : ℝ) ^ n)⁻¹) ^ k *
        (∑ xs : Fin k → Fin n → Bool,
          bitToSign (evalB2Vec C (concatVecs xs)) * bitToSign (directProdComp g f xs)) *
        (((2 ^ n) ^ k : Nat) : ℝ) =
      ∑ xs : Fin k → Fin n → Bool,
        bitToSign (evalB2Vec C (concatVecs xs)) * bitToSign (directProdComp g f xs) := by
    calc
      (((2 : ℝ) ^ n)⁻¹) ^ k *
        (∑ xs : Fin k → Fin n → Bool,
          bitToSign (evalB2Vec C (concatVecs xs)) * bitToSign (directProdComp g f xs)) *
        (((2 ^ n) ^ k : Nat) : ℝ)
          = ((((2 : ℝ) ^ n)⁻¹) ^ k * (((2 ^ n) ^ k : Nat) : ℝ)) *
              (∑ xs : Fin k → Fin n → Bool,
                bitToSign (evalB2Vec C (concatVecs xs)) * bitToSign (directProdComp g f xs)) := by ring
      _ = ∑ xs : Fin k → Fin n → Bool,
            bitToSign (evalB2Vec C (concatVecs xs)) * bitToSign (directProdComp g f xs) := by
            rw [hinv_eq, one_mul]
  rw [hlhs, hsum_eq] at hmul
  linarith

/-- **Noise-Stability Amplification Theorem (`od04_noise_stab_amplification`):**
Combining `od04_direct_product_amplification` with the Cauchy–Schwarz noise-stability bound
`expBias_le_sqrt_noiseStab`, any `(k * n)`-input `B2Circuit` of size `≤ s` agrees with `g ∘ f^k`
on at most
`(1/2 + (1/2) √(NoiseStab_{1 - p}(g)) + (3/2) k p ε + (1/2) k funcBias(f)) · (2^n)^k` inputs. -/
theorem od04_noise_stab_amplification {k n s : Nat}
    (g : (Fin k → Bool) → Bool) {f : (Fin n → Bool) → Bool}
    {μ : (Fin n → Bool) → ℝ} {p ε : ℝ} (hμ : IsRealHardcoreMeasure f μ s p ε)
    {C : B2Circuit} (hC_wf : C.WellFormed) (hC_vc : C.varCount = k * n) (hC_sz : C.size ≤ s) :
    (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
      (1 / 2 + (1 / 2) * Real.sqrt (noiseStab (1 - p) (boolToSignFun g)) +
        (3 / 2) * (k : ℝ) * p * ε + (1 / 2) * (k : ℝ) * funcBias f) *
        (((2 ^ n) ^ k : Nat) : ℝ) := by
  have hamp := od04_direct_product_amplification g hμ hC_wf hC_vc hC_sz
  have hcs := expBias_le_sqrt_noiseStab (le_of_lt hμ.1) hμ.2.1 (boolToSignFun g)
  have hpow_nn : (0 : ℝ) ≤ (((2 ^ n) ^ k : Nat) : ℝ) := by positivity
  nlinarith

/-- **End-to-End Bridge from Mild Hardness (`od04_amplification_from_mild_hardness`):**
Plugs `ImpagliazzoHardcoreCore.impagliazzo_hardcore_measure_exists` directly into
`od04_direct_product_amplification` and `od04_noise_stab_amplification`: if `f` is `δ`-mildly
hard against `B2Circuit`s of size `majorityCircuitSizeBound (impagliazzoRounds ε δ) s`, then
every `(k * n)`-input `B2Circuit` of size `≤ s` agrees with `g ∘ f^k` on at most
`(1/2 + (1/2) ExpBias_δ(g) + (3/2) k δ ε + (1/2) k funcBias(f)) · (2^n)^k`
`≤ (1/2 + (1/2) √(NoiseStab_{1 - δ}(g)) + (3/2) k δ ε + (1/2) k funcBias(f)) · (2^n)^k` inputs. -/
theorem od04_amplification_from_mild_hardness {k n s : Nat}
    (g : (Fin k → Bool) → Bool) {f : (Fin n → Bool) → Bool}
    {δ ε : ℚ} (hδ0 : (0 : ℚ) < δ) (hδ1 : δ ≤ 1) (hε0 : (0 : ℚ) < ε)
    (hhard : IsMildlyHardB2 f (majorityCircuitSizeBound (impagliazzoRounds ε δ) s) δ)
    {C : B2Circuit} (hC_wf : C.WellFormed) (hC_vc : C.varCount = k * n) (hC_sz : C.size ≤ s) :
    (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
      (1 / 2 + (1 / 2) * expBias (δ : ℝ) (boolToSignFun g) +
        (3 / 2) * (k : ℝ) * (δ : ℝ) * (ε : ℝ) + (1 / 2) * (k : ℝ) * funcBias f) *
        (((2 ^ n) ^ k : Nat) : ℝ) ∧
    (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
      (1 / 2 + (1 / 2) * Real.sqrt (noiseStab (1 - (δ : ℝ)) (boolToSignFun g)) +
        (3 / 2) * (k : ℝ) * (δ : ℝ) * (ε : ℝ) + (1 / 2) * (k : ℝ) * funcBias f) *
        (((2 ^ n) ^ k : Nat) : ℝ) := by
  obtain ⟨μ, hdense, hhc⟩ := impagliazzo_hardcore_measure_exists hδ0 hδ1 hε0 hhard
  obtain ⟨μ', hμ'⟩ := realHardcoreMeasure_of_impagliazzo hδ0 hδ1 hdense hhc
  exact ⟨od04_direct_product_amplification g hμ' hC_wf hC_vc hC_sz,
    od04_noise_stab_amplification g hμ' hC_wf hC_vc hC_sz⟩

/-- **Amplification from Any Explicit Hardcore Set (`od04_amplification_from_hardcore_set`):**
Given any explicit `p`-dense `(s, ε)`-hardcore set `H` for a balanced function `f` (in particular
any `2δ`-dense hardcore set `H` with `p = 2δ`, or a `(δ/2)`-dense set from
`impagliazzo_hardcore_set_exists`), every `(k * n)`-input `B2Circuit` of size `≤ s` agrees with
`g ∘ f^k` on at most `(1/2 + (1/2) √(NoiseStab_{1 - p}(g)) + (3/2) k p ε) · (2^n)^k` inputs. -/
theorem od04_amplification_from_hardcore_set {k n s : Nat}
    (g : (Fin k → Bool) → Bool) {f : (Fin n → Bool) → Bool}
    (hbal : uniformExpect (boolToSignFun f) = 0)
    {H : (Fin n → Bool) → Bool} {p ε : ℝ} (hH : IsExplicitHardcoreSet f H s p ε)
    {C : B2Circuit} (hC_wf : C.WellFormed) (hC_vc : C.varCount = k * n) (hC_sz : C.size ≤ s) :
    (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
      (1 / 2 + (1 / 2) * expBias p (boolToSignFun g) + (3 / 2) * (k : ℝ) * p * ε) *
        (((2 ^ n) ^ k : Nat) : ℝ) ∧
    (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
      (1 / 2 + (1 / 2) * Real.sqrt (noiseStab (1 - p) (boolToSignFun g)) +
        (3 / 2) * (k : ℝ) * p * ε) *
        (((2 ^ n) ^ k : Nat) : ℝ) := by
  obtain ⟨μ, hμ⟩ := realHardcoreMeasure_of_explicitHardcoreSet hH
  have hb0 := funcBias_eq_zero_of_balanced hbal
  have h1 := od04_direct_product_amplification g hμ hC_wf hC_vc hC_sz
  have h2 := od04_noise_stab_amplification g hμ hC_wf hC_vc hC_sz
  rw [hb0, mul_zero, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- **Consistency Bridge to Yao's XOR Lemma (`od04_recovers_yao_xor_bound`):**
Instantiating `od04_direct_product_amplification` with `g = parityBool k` recovers exponential
`(1 - p)^k` decay for `YaoXORAndImpagliazzoHardcore.xorFold f` (since `directProdComp (parityBool k) f`
is definitionally `xorFold f`). -/
theorem od04_recovers_yao_xor_bound {k n s : Nat} {f : (Fin n → Bool) → Bool}
    (hbal : uniformExpect (boolToSignFun f) = 0)
    {μ : (Fin n → Bool) → ℝ} {p ε : ℝ} (hμ : IsRealHardcoreMeasure f μ s p ε)
    {C : B2Circuit} (hC_wf : C.WellFormed) (hC_vc : C.varCount = k * n) (hC_sz : C.size ≤ s) :
    (countTuples k n (fun xs =>
      decide (evalB2Vec C (concatVecs xs) = PNP.YaoXORAndImpagliazzoHardcore.xorFold f xs)) : ℝ) ≤
      (1 / 2 + (1 / 2) * (1 - p) ^ k + (3 / 2) * (k : ℝ) * p * ε) *
        (((2 ^ n) ^ k : Nat) : ℝ) := by
  have heq : directProdComp (parityBool k) f = PNP.YaoXORAndImpagliazzoHardcore.xorFold f := rfl
  have hamp := od04_direct_product_amplification (parityBool k) hμ hC_wf hC_vc hC_sz
  rw [heq, parity_expBias, funcBias_eq_zero_of_balanced hbal, mul_zero, add_zero] at hamp
  exact hamp

end DirectProductAmplification

end PNP.OD04HardcoreAmplificationCore
