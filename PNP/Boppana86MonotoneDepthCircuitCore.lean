/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone Bounded-Depth Circuits, `p`-Biased Distributions, and Threshold Restrictions

This module lays the core semantic and probabilistic foundations for formalizing
Ravi B. Boppana, *"Threshold functions and bounded depth monotone circuits"*,
*Journal of Computer and System Sciences* 32(2):222–229 (1986),
`doi:10.1016/0022-0000(86)90027-9` (preliminary *STOC '84*, pp. 475–479,
`doi:10.1145/800057.808716`).

## Main Definitions and Results

1. **Threshold Functions and Monotonicity (`Section 1`):**
   - `hammingWeight`, `thK n k` (`Th_k^n(x) = (|x| ≥ k)`), and `maj n` (`MAJ_n = Th_{⌈n/2⌉}^n`).
   - `MonotoneFn`, exact minterms (`IsMinterm`) and maxterms (`IsMaxterm`), canonical
     DNF/CNF characterizations (`monotone_iff_exists_minterm`, `monotone_iff_forall_maxterm`),
     and exact minterm/maxterm characterization of `Th_k^n`.
2. **Unbounded-Fan-In Bounded-Depth Monotone Circuits (`Section 2`):**
   - Inductive unbounded-fan-in monotone circuits `MonAC0 n` (constants `0`/`1`, positive
     variables `x_i`, unbounded `AND`, unbounded `OR`, zero negations), with `eval`,
     `gateCount`, `depth`, and `eval_monotone`.
   - General unbounded-fan-in monotone DAG circuits `MonDAG n` (supporting gate sharing,
     skip-layer wires, and arbitrary mixing of `AND`/`OR` gates), together with `eval`,
     `gateCount`, `depth`, and `eval_monotone`.
   - Alternating layered monotone DAG circuits `LayeredMonAC0 n d topOr m`, supporting shared
     gates across layers, with `evalLayer`, `evalOut`, `gateCount`, and `evalOut_monotone`.
3. **`p`-Biased Product Distributions and Boppana's Width Formulas (`Section 3`):**
   - Product weight `muWeight p x = ∏ i, (if x i then p else 1 - p)` and acceptance
     probability `probP p f`.
   - Normalization (`probP_const_true`, `probP_const_false`), complementation, monotonicity
     in the function (`probP_mono_fn`) and in the bias parameter (`probP_mono_in_p`).
   - Boppana's exact minterm and maxterm width formulas:
     `probP_andTerm : probP p (andTerm S) = p ^ S.card` and
     `probP_orClause : probP p (orClause S) = 1 - (1 - p) ^ S.card`.
4. **Biased Monotone Restrictions (`Section 4`):**
   - `MonRestrict n := Fin n → Option Bool` (`none` = free `*`, `some false` = `0`,
     `some true` = `1`), `stars`, `zeroVars`, `oneVars`, `apply`, `embed`, and exact
     preservation of `Th_k^n` under weight-counting restrictions (`thK_restrict`,
     `thK_restrict_embed`, and `thK_zeroPad_eq`).
-/

namespace PNP.Boppana86

open Finset
open scoped Classical

/-! ## Section 1: Threshold Functions, Monotonicity, Minterms, and Maxterms -/

/-- Hamming weight of a Boolean input `x : Fin n → Bool`: number of coordinates equal to `true`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

/-- The `k`-threshold function `Th_k^n(x)` outputting `true` iff `hammingWeight x ≥ k`. -/
def thK (n k : ℕ) (x : Fin n → Bool) : Bool :=
  decide (k ≤ hammingWeight x)

/-- The majority function `MAJ_n = Th_{⌈n/2⌉}^n` on `n` Boolean inputs. -/
def maj (n : ℕ) (x : Fin n → Bool) : Bool :=
  thK n ((n + 1) / 2) x

/-- Pointwise order on Boolean assignments `Fin n → Bool`. -/
def BoolLe {n : ℕ} (x y : Fin n → Bool) : Prop :=
  ∀ i : Fin n, x i = true → y i = true

/-- A Boolean function `f : (Fin n → Bool) → Bool` is monotone if increasing coordinates
from `false` to `true` can never flip the output from `true` to `false`. -/
def MonotoneFn {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, BoolLe x y → f x = true → f y = true

/-- Indicator assignment `1_S` that is `true` on `S` and `false` outside `S`. -/
def indicator {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

/-- Complement indicator assignment `1_{Sᶜ}` that is `false` on `S` and `true` outside `S`. -/
def coIndicator {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∉ S)

/-- Monotone conjunction (`AND`) of the variables in `S`. -/
def andTerm {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (∀ i ∈ S, x i = true)

/-- Monotone disjunction (`OR`) of the variables in `S`. -/
def orClause {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (∃ i ∈ S, x i = true)

/-- The Hamming weight of `indicator S` equals `S.card`. -/
@[simp] theorem hammingWeight_indicator {n : ℕ} (S : Finset (Fin n)) :
    hammingWeight (indicator S) = S.card := by
  unfold hammingWeight indicator
  have h : (Finset.univ.filter fun i : Fin n => decide (i ∈ S) = true) = S := by
    ext i
    simp
  rw [h]

/-- The Hamming weight of `coIndicator S` equals `n - S.card`. -/
@[simp] theorem hammingWeight_coIndicator {n : ℕ} (S : Finset (Fin n)) :
    hammingWeight (coIndicator S) = n - S.card := by
  unfold hammingWeight coIndicator
  have h : (Finset.univ.filter fun i : Fin n => decide (i ∉ S) = true) = Sᶜ := by
    ext i
    simp
  rw [h, Finset.card_compl, Fintype.card_fin]

/-- Hamming weight is monotone with respect to `BoolLe`. -/
theorem hammingWeight_mono {n : ℕ} {x y : Fin n → Bool} (hxy : BoolLe x y) :
    hammingWeight x ≤ hammingWeight y := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hxy i hi

/-- `hammingWeight x ≤ n` for every `x : Fin n → Bool`. -/
theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  calc hammingWeight x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

/-- `Th_k^n` is a monotone Boolean function for all `n` and `k`. -/
theorem thK_monotone (n k : ℕ) : MonotoneFn (thK n k) := by
  intro x y hxy hx
  unfold thK at hx ⊢
  simp only [decide_eq_true_eq] at hx ⊢
  exact le_trans hx (hammingWeight_mono hxy)

/-- `MAJ_n` is a monotone Boolean function for every `n`. -/
theorem maj_monotone (n : ℕ) : MonotoneFn (maj n) :=
  thK_monotone n ((n + 1) / 2)

/-- `Th_0^n` is the constant `true` function. -/
@[simp] theorem thK_zero (n : ℕ) (x : Fin n → Bool) : thK n 0 x = true := by
  simp [thK]

/-- `Th_k^n` is identically `false` when `k > n`. -/
theorem thK_gt {n k : ℕ} (hk : n < k) (x : Fin n → Bool) : thK n k x = false := by
  unfold thK
  simp only [decide_eq_false_iff_not, not_le]
  exact lt_of_le_of_lt (hammingWeight_le x) hk

/-- `Th_1^n` equals the `n`-variable `OR` clause. -/
theorem thK_one_eq_or (n : ℕ) (x : Fin n → Bool) : thK n 1 x = orClause Finset.univ x := by
  unfold thK orClause hammingWeight
  simp only [Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- `Th_n^n` equals the `n`-variable `AND` term. -/
theorem thK_n_eq_and (n : ℕ) (x : Fin n → Bool) : thK n n x = andTerm Finset.univ x := by
  unfold thK andTerm hammingWeight
  have hiff : n ≤ (Finset.univ.filter fun i : Fin n => x i = true).card ↔
      ∀ i ∈ (Finset.univ : Finset (Fin n)), x i = true := by
    constructor
    · intro h i _
      have heq : (Finset.univ.filter fun j : Fin n => x j = true) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using h)
      have hi : i ∈ Finset.univ.filter fun j : Fin n => x j = true := by
        rw [heq]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    · intro h
      have heq : (Finset.univ.filter fun j : Fin n => x j = true) = Finset.univ := by
        ext j; simp [h j (Finset.mem_univ j)]
      rw [heq, Finset.card_univ, Fintype.card_fin]
  exact decide_eq_decide.mpr hiff

/-- A minterm of `f` is a minimal set `S ⊆ Fin n` whose indicator satisfies `f`. -/
def IsMinterm {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : Prop :=
  f (indicator S) = true ∧ ∀ T ⊂ S, f (indicator T) = false

/-- A maxterm of `f` is a minimal set `M ⊆ Fin n` whose co-indicator falsifies `f`. -/
def IsMaxterm {n : ℕ} (f : (Fin n → Bool) → Bool) (M : Finset (Fin n)) : Prop :=
  f (coIndicator M) = false ∧ ∀ N ⊂ M, f (coIndicator N) = true

/-- Every monotone function evaluates to `true` iff some minterm is all `true` under `x`. -/
theorem monotone_iff_exists_minterm {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : MonotoneFn f)
    (x : Fin n → Bool) :
    f x = true ↔ ∃ S : Finset (Fin n), IsMinterm f S ∧ andTerm S x = true := by
  constructor
  · intro hx
    let ones : Finset (Fin n) := Finset.univ.filter fun i => x i = true
    have hones : indicator ones = x := by
      funext i
      unfold indicator ones
      cases hxi : x i <;> simp [hxi]
    have hmin : ∀ m : ℕ, (∃ S ⊆ ones, S.card ≤ m ∧ f (indicator S) = true) →
        ∃ S ⊆ ones, IsMinterm f S := by
      intro m
      induction m with
      | zero =>
          rintro ⟨S, hSo, hSc, hfS⟩
          refine ⟨S, hSo, hfS, fun T hTS => ?_⟩
          have hlt := Finset.card_lt_card hTS
          omega
      | succ m ih =>
          rintro ⟨S, hSo, hSc, hfS⟩
          by_cases hsub : ∃ T ⊂ S, f (indicator T) = true
          · rcases hsub with ⟨T, hTS, hfT⟩
            have hTcard : T.card ≤ m := Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hTS) hSc)
            exact ih ⟨T, Finset.Subset.trans hTS.1 hSo, hTcard, hfT⟩
          · refine ⟨S, hSo, hfS, fun T hTS => ?_⟩
            cases hfT : f (indicator T)
            · rfl
            · exact absurd ⟨T, hTS, hfT⟩ hsub
    obtain ⟨S, hSo, hminS⟩ := hmin ones.card ⟨ones, Finset.Subset.refl _, le_rfl, by rwa [hones]⟩
    refine ⟨S, hminS, ?_⟩
    unfold andTerm
    simp only [decide_eq_true_eq]
    intro i hi
    exact (Finset.mem_filter.mp (hSo hi)).2
  · rintro ⟨S, ⟨hfS, _⟩, hterm⟩
    unfold andTerm at hterm
    simp only [decide_eq_true_eq] at hterm
    apply hf (indicator S) x _ hfS
    intro i hi
    unfold indicator at hi
    simp only [decide_eq_true_eq] at hi
    exact hterm i hi

/-- Every monotone function evaluates to `false` iff some maxterm is all `false` under `x`. -/
theorem monotone_false_iff_exists_maxterm {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : MonotoneFn f)
    (x : Fin n → Bool) :
    f x = false ↔ ∃ M : Finset (Fin n), IsMaxterm f M ∧ orClause M x = false := by
  constructor
  · intro hx
    let zeros : Finset (Fin n) := Finset.univ.filter fun i => x i = false
    have hzeros : coIndicator zeros = x := by
      funext i
      unfold coIndicator zeros
      cases hxi : x i <;> simp [hxi]
    have hmin : ∀ m : ℕ, (∃ M ⊆ zeros, M.card ≤ m ∧ f (coIndicator M) = false) →
        ∃ M ⊆ zeros, IsMaxterm f M := by
      intro m
      induction m with
      | zero =>
          rintro ⟨M, hMz, hMc, hfM⟩
          refine ⟨M, hMz, hfM, fun N hNM => ?_⟩
          have hlt := Finset.card_lt_card hNM
          omega
      | succ m ih =>
          rintro ⟨M, hMz, hMc, hfM⟩
          by_cases hsub : ∃ N ⊂ M, f (coIndicator N) = false
          · rcases hsub with ⟨N, hNM, hfN⟩
            have hNcard : N.card ≤ m := Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hNM) hMc)
            exact ih ⟨N, Finset.Subset.trans hNM.1 hMz, hNcard, hfN⟩
          · refine ⟨M, hMz, hfM, fun N hNM => ?_⟩
            cases hfN : f (coIndicator N)
            · exact absurd ⟨N, hNM, hfN⟩ hsub
            · rfl
    obtain ⟨M, hMz, hmaxM⟩ := hmin zeros.card ⟨zeros, Finset.Subset.refl _, le_rfl, by rwa [hzeros]⟩
    refine ⟨M, hmaxM, ?_⟩
    unfold orClause
    simp only [decide_eq_false_iff_not, not_exists]
    rintro i ⟨hi, hxi⟩
    have hfalse := (Finset.mem_filter.mp (hMz hi)).2
    rw [hfalse] at hxi
    exact Bool.false_ne_true hxi
  · rintro ⟨M, ⟨hfM, _⟩, hcl⟩
    unfold orClause at hcl
    simp only [decide_eq_false_iff_not, not_exists] at hcl
    cases hfx : f x
    · rfl
    · have hle : BoolLe x (coIndicator M) := by
        intro i hxi
        unfold coIndicator
        simp only [decide_eq_true_eq]
        intro hiM
        exact hcl i ⟨hiM, hxi⟩
      have htrue := hf x (coIndicator M) hle hfx
      rw [hfM] at htrue
      exact absurd htrue Bool.false_ne_true

/-- Dual canonical characterization: a monotone function evaluates to `true` iff every
maxterm contains at least one `true` variable. -/
theorem monotone_iff_forall_maxterm {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : MonotoneFn f)
    (x : Fin n → Bool) :
    f x = true ↔ ∀ M : Finset (Fin n), IsMaxterm f M → orClause M x = true := by
  constructor
  · intro hx M hM
    cases hcl : orClause M x
    · have hfalse := (monotone_false_iff_exists_maxterm hf x).mpr ⟨M, hM, hcl⟩
      rw [hfalse] at hx
      exact absurd hx Bool.false_ne_true
    · rfl
  · intro hall
    cases hfx : f x
    · obtain ⟨M, hM, hcl⟩ := (monotone_false_iff_exists_maxterm hf x).mp hfx
      have htrue := hall M hM
      rw [hcl] at htrue
      exact absurd htrue Bool.false_ne_true
    · rfl

/-- The minterms of `Th_k^n` are precisely the `k`-element subsets of `Fin n`. -/
theorem thK_isMinterm_iff {n k : ℕ} (S : Finset (Fin n)) :
    IsMinterm (thK n k) S ↔ S.card = k := by
  constructor
  · rintro ⟨hS, hmin⟩
    unfold thK at hS
    simp only [hammingWeight_indicator, decide_eq_true_eq] at hS
    by_contra hne
    have hgt : k < S.card := lt_of_le_of_ne hS (Ne.symm hne)
    have hneS : S.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le k) hgt)
    obtain ⟨a, ha⟩ := hneS
    have hsub : S.erase a ⊂ S := Finset.erase_ssubset ha
    have hfalse := hmin (S.erase a) hsub
    unfold thK at hfalse
    simp only [hammingWeight_indicator, decide_eq_false_iff_not, not_le,
      Finset.card_erase_of_mem ha] at hfalse
    omega
  · intro hcard
    refine ⟨?_, fun T hTS => ?_⟩
    · simp [thK, hcard]
    · unfold thK
      simp only [hammingWeight_indicator, decide_eq_false_iff_not, not_le]
      have hlt := Finset.card_lt_card hTS
      omega

/-- The maxterms of `Th_k^n` (for `1 ≤ k ≤ n`) are precisely the `(n - k + 1)`-element subsets. -/
theorem thK_isMaxterm_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (M : Finset (Fin n)) :
    IsMaxterm (thK n k) M ↔ M.card = n - k + 1 := by
  constructor
  · rintro ⟨hM, hmin⟩
    unfold thK at hM
    simp only [hammingWeight_coIndicator, decide_eq_false_iff_not, not_le] at hM
    have hge : n - k + 1 ≤ M.card := by omega
    by_contra hne
    have hgt : n - k + 1 < M.card := lt_of_le_of_ne hge (Ne.symm hne)
    have hneM : M.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hneM
    have htrue := hmin (M.erase a) (Finset.erase_ssubset ha)
    unfold thK at htrue
    simp only [hammingWeight_coIndicator, decide_eq_true_eq, Finset.card_erase_of_mem ha] at htrue
    omega
  · intro hcard
    refine ⟨?_, fun N hNM => ?_⟩
    · unfold thK
      simp only [hammingWeight_coIndicator, decide_eq_false_iff_not, not_le]
      omega
    · unfold thK
      simp only [hammingWeight_coIndicator, decide_eq_true_eq]
      have hlt := Finset.card_lt_card hNM
      omega

/-! ## Section 2: Unbounded-Fan-In Bounded-Depth Monotone Circuits (`MonAC0`, `MonDAG`, `LayeredMonAC0`) -/

/-- Unbounded-fan-in monotone circuit (formula/tree view) over `n` Boolean inputs,
containing only constants `0`/`1`, positive variables `x_i`, unbounded `AND`, and unbounded `OR`. -/
inductive MonAC0 (n : ℕ) where
  | const : Bool → MonAC0 n
  | var : Fin n → MonAC0 n
  | andGate : List (MonAC0 n) → MonAC0 n
  | orGate : List (MonAC0 n) → MonAC0 n

mutual
  /-- Evaluation of a `MonAC0` circuit on input `x : Fin n → Bool`. -/
  def MonAC0.eval {n : ℕ} : MonAC0 n → (Fin n → Bool) → Bool
    | .const b, _ => b
    | .var i, x => x i
    | .andGate cs, x => MonAC0.evalAnd cs x
    | .orGate cs, x => MonAC0.evalOr cs x

  /-- Conjunction over a list of `MonAC0` subcircuits. -/
  def MonAC0.evalAnd {n : ℕ} : List (MonAC0 n) → (Fin n → Bool) → Bool
    | [], _ => true
    | c :: cs, x => c.eval x && MonAC0.evalAnd cs x

  /-- Disjunction over a list of `MonAC0` subcircuits. -/
  def MonAC0.evalOr {n : ℕ} : List (MonAC0 n) → (Fin n → Bool) → Bool
    | [], _ => false
    | c :: cs, x => c.eval x || MonAC0.evalOr cs x
end

mutual
  /-- Number of `AND`/`OR` gates in a `MonAC0` tree. -/
  def MonAC0.gateCount {n : ℕ} : MonAC0 n → ℕ
    | .const _ => 0
    | .var _ => 0
    | .andGate cs => 1 + MonAC0.gateCountList cs
    | .orGate cs => 1 + MonAC0.gateCountList cs

  /-- Sum of `gateCount` over a list of `MonAC0` subcircuits. -/
  def MonAC0.gateCountList {n : ℕ} : List (MonAC0 n) → ℕ
    | [] => 0
    | c :: cs => c.gateCount + MonAC0.gateCountList cs
end

mutual
  /-- Gate depth of a `MonAC0` tree (`0` for constants/variables, `1 + max` for `AND`/`OR`). -/
  def MonAC0.depth {n : ℕ} : MonAC0 n → ℕ
    | .const _ => 0
    | .var _ => 0
    | .andGate cs => 1 + MonAC0.depthList cs
    | .orGate cs => 1 + MonAC0.depthList cs

  /-- Maximum depth over a list of `MonAC0` subcircuits (`0` on `[]`). -/
  def MonAC0.depthList {n : ℕ} : List (MonAC0 n) → ℕ
    | [] => 0
    | c :: cs => max c.depth (MonAC0.depthList cs)
end

mutual
  /-- Every `MonAC0` circuit computes a monotone Boolean function. -/
  theorem MonAC0.eval_monotone {n : ℕ} : (C : MonAC0 n) → MonotoneFn C.eval
    | .const _, _, _, _, hx => hx
    | .var i, _, _, hxy, hx => hxy i hx
    | .andGate cs, x, y, hxy, hx => MonAC0.evalAnd_monotone cs x y hxy hx
    | .orGate cs, x, y, hxy, hx => MonAC0.evalOr_monotone cs x y hxy hx

  /-- Monotonicity of `MonAC0.evalAnd`. -/
  theorem MonAC0.evalAnd_monotone {n : ℕ} :
      (cs : List (MonAC0 n)) → MonotoneFn (MonAC0.evalAnd cs)
    | [], _, _, _, _ => rfl
    | c :: cs, x, y, hxy, hx => by
        simp only [MonAC0.evalAnd, Bool.and_eq_true] at hx ⊢
        exact ⟨MonAC0.eval_monotone c x y hxy hx.1, MonAC0.evalAnd_monotone cs x y hxy hx.2⟩

  /-- Monotonicity of `MonAC0.evalOr`. -/
  theorem MonAC0.evalOr_monotone {n : ℕ} :
      (cs : List (MonAC0 n)) → MonotoneFn (MonAC0.evalOr cs)
    | [], _, _, _, hx => hx
    | c :: cs, x, y, hxy, hx => by
        simp only [MonAC0.evalOr, Bool.or_eq_true] at hx ⊢
        rcases hx with h1 | h2
        · exact Or.inl (MonAC0.eval_monotone c x y hxy h1)
        · exact Or.inr (MonAC0.evalOr_monotone cs x y hxy h2)
end

/-- `MonAC0.evalAnd cs x = true` iff every subcircuit `c ∈ cs` evaluates to `true`. -/
theorem MonAC0.evalAnd_eq_true_iff {n : ℕ} (cs : List (MonAC0 n)) (x : Fin n → Bool) :
    MonAC0.evalAnd cs x = true ↔ ∀ c ∈ cs, c.eval x = true := by
  induction cs with
  | nil => simp [MonAC0.evalAnd]
  | cons c cs ih =>
      simp only [MonAC0.evalAnd, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

/-- `MonAC0.evalOr cs x = true` iff some subcircuit `c ∈ cs` evaluates to `true`. -/
theorem MonAC0.evalOr_eq_true_iff {n : ℕ} (cs : List (MonAC0 n)) (x : Fin n → Bool) :
    MonAC0.evalOr cs x = true ↔ ∃ c ∈ cs, c.eval x = true := by
  induction cs with
  | nil => simp [MonAC0.evalOr]
  | cons c cs ih =>
      simp only [MonAC0.evalOr, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, ih]

/-- A single gate inside an unbounded-fan-in monotone DAG circuit (`MonDAG n`).
Each gate is either an `OR` (`isOr = true`) or an `AND` (`isOr = false`) over
a list of direct input variables `vars` and a list of earlier gate indices `wires`.
An empty `AND` evaluates to `true` and an empty `OR` evaluates to `false`. -/
structure MonDAGGate (n : ℕ) where
  -- Polarity: `true` for an `OR` gate, `false` for an `AND` gate.
  isOr : Bool
  -- Direct input variables feeding into this gate.
  vars : List (Fin n)
  -- Earlier gate indices feeding into this gate (only indices `< idx` are valid).
  wires : List ℕ

/-- An unbounded-fan-in monotone DAG circuit over `n` Boolean inputs, permitting arbitrary
gate sharing across layers and zero negations. -/
structure MonDAG (n : ℕ) where
  -- Topologically ordered gate list; gate `i` may only reference gates `< i`.
  gates : List (MonDAGGate n)
  -- Output gate index (if out of range, defaults to `false`).
  output : ℕ

/-- Well-formedness of a `MonDAG`: every wire points to a strictly earlier gate and
`output` points to a valid gate (when `gates` is nonempty). -/
def MonDAG.WellFormed {n : ℕ} (C : MonDAG n) : Prop :=
  (∀ i (hi : i < C.gates.length), ∀ j ∈ (C.gates[i]'hi).wires, j < i) ∧
  (C.gates.length = 0 ∨ C.output < C.gates.length)

/-- Gate count (circuit size) of a `MonDAG`. -/
def MonDAG.gateCount {n : ℕ} (C : MonDAG n) : ℕ :=
  C.gates.length

/-- Evaluate a single `MonDAGGate` given the already-evaluated list `prev` of earlier gates. -/
def MonDAGGate.evalStep {n : ℕ} (g : MonDAGGate n) (x : Fin n → Bool) (prev : List Bool) : Bool :=
  if g.isOr then
    g.vars.any (fun i => x i) || g.wires.any (fun j => prev.getD j false)
  else
    g.vars.all (fun i => x i) && g.wires.all (fun j => prev.getD j true)

/-- Sequential evaluation of all gates in a `MonDAG`. -/
def MonDAG.evalAll {n : ℕ} (gs : List (MonDAGGate n)) (x : Fin n → Bool) : List Bool :=
  gs.foldl (fun prev g => prev ++ [g.evalStep x prev]) []

/-- Output evaluation of a `MonDAG` on input `x : Fin n → Bool`. -/
def MonDAG.eval {n : ℕ} (C : MonDAG n) (x : Fin n → Bool) : Bool :=
  (MonDAG.evalAll C.gates x).getD C.output false

/-- Depth of a single gate given the list `ds` of depths of earlier gates. -/
def MonDAGGate.depthStep {n : ℕ} (g : MonDAGGate n) (ds : List ℕ) : ℕ :=
  1 + g.wires.foldl (fun acc j => max acc (ds.getD j 0)) 0

/-- Depths of all gates in a `MonDAG`. -/
def MonDAG.depths {n : ℕ} (gs : List (MonDAGGate n)) : List ℕ :=
  gs.foldl (fun ds g => ds ++ [g.depthStep ds]) []

/-- Total depth of a `MonDAG`: maximum gate depth across all gates. -/
def MonDAG.depth {n : ℕ} (C : MonDAG n) : ℕ :=
  (MonDAG.depths C.gates).foldl max 0

private theorem list_getD_le_bool {l₁ l₂ : List Bool}
    (hlen : l₁.length = l₂.length)
    (hmono : ∀ j (hj : j < l₁.length), l₁[j]'hj = true → l₂[j]'(hlen ▸ hj) = true)
    (j : ℕ) (d : Bool) (h : l₁.getD j d = true) : l₂.getD j d = true := by
  by_cases hj : j < l₁.length
  · have hj₂ : j < l₂.length := hlen ▸ hj
    simp only [List.getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj₂,
      Option.getD_some] at h ⊢
    exact hmono j hj h
  · have hj₂ : ¬ j < l₂.length := by omega
    simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
      List.getElem?_eq_none (Nat.le_of_not_lt hj₂), Option.getD_none] at h ⊢
    exact h

private theorem evalAll_foldl_length {n : ℕ} (gs : List (MonDAGGate n)) (x : Fin n → Bool)
    (acc : List Bool) :
    (gs.foldl (fun prev g => prev ++ [g.evalStep x prev]) acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g rest ih =>
      simp only [List.foldl_cons, List.length_cons, ih, List.length_append, List.length_nil]
      omega

private theorem evalAll_foldl_mono {n : ℕ} (gs : List (MonDAGGate n)) {x y : Fin n → Bool}
    (hxy : BoolLe x y) :
    ∀ (acc₁ acc₂ : List Bool) (hlen : acc₁.length = acc₂.length),
      (∀ j (hj : j < acc₁.length), acc₁[j]'hj = true → acc₂[j]'(hlen ▸ hj) = true) →
      ∀ j (hj : j < (gs.foldl (fun prev g => prev ++ [g.evalStep x prev]) acc₁).length),
        (gs.foldl (fun prev g => prev ++ [g.evalStep x prev]) acc₁)[j]'hj = true →
        (gs.foldl (fun prev g => prev ++ [g.evalStep y prev]) acc₂)[j]'(by
          rw [evalAll_foldl_length] at hj ⊢; omega) = true := by
  induction gs with
  | nil =>
      intro acc₁ acc₂ hlen hmono j hj hval
      exact hmono j hj hval
  | cons g rest ih =>
      intro acc₁ acc₂ hlen hmono
      simp only [List.foldl_cons]
      have hstep : g.evalStep x acc₁ = true → g.evalStep y acc₂ = true := by
        unfold MonDAGGate.evalStep
        cases g.isOr
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true]
          rintro ⟨hv, hw⟩
          exact ⟨fun i hi => hxy i (hv i hi), fun j hj => list_getD_le_bool hlen hmono j true (hw j hj)⟩
        · simp only [↓reduceIte, Bool.or_eq_true, List.any_eq_true]
          rintro (⟨i, hi, hxi⟩ | ⟨j, hj, hprev⟩)
          · exact Or.inl ⟨i, hi, hxy i hxi⟩
          · exact Or.inr ⟨j, hj, list_getD_le_bool hlen hmono j false hprev⟩
      refine ih (acc₁ ++ [g.evalStep x acc₁]) (acc₂ ++ [g.evalStep y acc₂]) (by simp [hlen]) ?_
      intro j hj hval
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < acc₁.length
      · have hlt₂ : j < acc₂.length := hlen ▸ hlt
        rw [List.getElem_append_left hlt] at hval
        rw [List.getElem_append_left hlt₂]
        exact hmono j hlt hval
      · have heq : j = acc₁.length := by omega
        subst heq
        have h1 : (acc₁ ++ [g.evalStep x acc₁])[acc₁.length]'(by simp) = g.evalStep x acc₁ := by
          simp
        have h2 : (acc₂ ++ [g.evalStep y acc₂])[acc₁.length]'(by simp [hlen]) = g.evalStep y acc₂ := by
          rw [List.getElem_append_right (by omega)]
          simp [hlen]
        rw [h1] at hval
        rw [h2]
        exact hstep hval

/-- Every `MonDAG` circuit computes a monotone Boolean function. -/
theorem MonDAG.eval_monotone {n : ℕ} (C : MonDAG n) : MonotoneFn C.eval := by
  intro x y hxy hx
  unfold MonDAG.eval MonDAG.evalAll at hx ⊢
  have hlen : (C.gates.foldl (fun prev g => prev ++ [g.evalStep x prev]) []).length =
      (C.gates.foldl (fun prev g => prev ++ [g.evalStep y prev]) []).length := by
    rw [evalAll_foldl_length, evalAll_foldl_length]
  have hmono := evalAll_foldl_mono C.gates hxy [] [] rfl (fun j hj => by simp at hj)
  exact list_getD_le_bool hlen hmono C.output false hx

/-- An alternating layered monotone DAG circuit of depth `d`, top polarity `topOr`, and
top-layer width `m` on `n` variables. Layer `1` takes direct variable subsets; each
subsequent layer flips polarity and takes unbounded fan-in inputs from the previous layer. -/
inductive LayeredMonAC0 (n : ℕ) : ℕ → Bool → ℕ → Type where
  | layer1 (isOr : Bool) (m : ℕ) (inputs : Fin m → Finset (Fin n)) :
      LayeredMonAC0 n 1 isOr m
  | nextLayer {d m₀ : ℕ} {prevOr : Bool} (prev : LayeredMonAC0 n d prevOr m₀)
      (m : ℕ) (wires : Fin m → Finset (Fin m₀)) :
      LayeredMonAC0 n (d + 1) (!prevOr) m

/-- Vector evaluation of all gates in the top layer of a `LayeredMonAC0` circuit. -/
def LayeredMonAC0.evalLayer {n : ℕ} :
    {d m : ℕ} → {topOr : Bool} → LayeredMonAC0 n d topOr m →
      (Fin n → Bool) → Fin m → Bool
  | _, _, _, .layer1 isOr _ inputs, x, g =>
      if isOr then orClause (inputs g) x else andTerm (inputs g) x
  | _, _, _, .nextLayer (prevOr := prevOr) prev _ wires, x, g =>
      let prevVals := prev.evalLayer x
      if !prevOr then
        decide (∃ j ∈ wires g, prevVals j = true)
      else
        decide (∀ j ∈ wires g, prevVals j = true)

/-- Total number of gates across all layers of a `LayeredMonAC0` circuit. -/
def LayeredMonAC0.gateCount {n : ℕ} :
    {d m : ℕ} → {topOr : Bool} → LayeredMonAC0 n d topOr m → ℕ
  | _, _, _, .layer1 _ m _ => m
  | _, _, _, .nextLayer prev m _ => prev.gateCount + m

/-- Evaluate a single-output (`m = 1`) layered monotone circuit. -/
def LayeredMonAC0.evalOut {n d : ℕ} {topOr : Bool} (C : LayeredMonAC0 n d topOr 1)
    (x : Fin n → Bool) : Bool :=
  C.evalLayer x ⟨0, Nat.zero_lt_one⟩

/-- Every gate in a `LayeredMonAC0` circuit computes a monotone Boolean function. -/
theorem LayeredMonAC0.evalLayer_monotone {n d m : ℕ} {topOr : Bool}
    (C : LayeredMonAC0 n d topOr m) (g : Fin m) : MonotoneFn (fun x => C.evalLayer x g) := by
  induction C with
  | layer1 isOr m inputs =>
      intro x y hxy hx
      simp only [LayeredMonAC0.evalLayer] at hx ⊢
      cases isOr
      · simp only [Bool.false_eq_true, ↓reduceIte, andTerm, decide_eq_true_eq] at hx ⊢
        intro i hi
        exact hxy i (hx i hi)
      · simp only [↓reduceIte, orClause, decide_eq_true_eq] at hx ⊢
        rcases hx with ⟨i, hi, hxi⟩
        exact ⟨i, hi, hxy i hxi⟩
  | @nextLayer d m₀ prevOr prev m wires ih =>
      intro x y hxy hx
      simp only [LayeredMonAC0.evalLayer] at hx ⊢
      cases prevOr
      · simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hx ⊢
        rcases hx with ⟨j, hj, hxj⟩
        exact ⟨j, hj, ih j x y hxy hxj⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hx ⊢
        intro j hj
        exact ih j x y hxy (hx j hj)

/-- Every single-output `LayeredMonAC0` circuit computes a monotone Boolean function. -/
theorem LayeredMonAC0.evalOut_monotone {n d : ℕ} {topOr : Bool} (C : LayeredMonAC0 n d topOr 1) :
    MonotoneFn C.evalOut :=
  C.evalLayer_monotone ⟨0, Nat.zero_lt_one⟩

/-! ## Section 3: `p`-Biased Product Distributions and Boppana's Width Bounds -/

/-- `p`-biased Bernoulli product weight of an assignment `x : Fin n → Bool`. -/
noncomputable def muWeight {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i then p else 1 - p

/-- Acceptance probability `Pr_{x ~ μ_p}[f(x) = true]` under the `p`-biased product distribution. -/
noncomputable def probP {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ x : Fin n → Bool, if f x then muWeight p x else 0

/-- Each `muWeight p x` is nonnegative for `p ∈ [0, 1]`. -/
theorem muWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) :
    0 ≤ muWeight p x := by
  unfold muWeight
  apply Finset.prod_nonneg
  intro i _
  cases x i <;> simp <;> linarith

/-- Product-sum factorization over Boolean assignments `Fin n → Bool`. -/
theorem sum_prod_bool {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ x : Fin n → Bool, ∏ i : Fin n, g i (x i) = ∏ i : Fin n, (g i false + g i true) := by
  have h := (Fintype.prod_sum g).symm
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  simp [add_comm]

/-- The `p`-biased weights sum to `1` over `{0, 1}^n`. -/
theorem sum_muWeight {n : ℕ} (p : ℝ) : ∑ x : Fin n → Bool, muWeight p x = 1 := by
  unfold muWeight
  rw [sum_prod_bool (fun _ b => if b then p else 1 - p)]
  simp

/-- The acceptance probability of the constant `true` function is `1`. -/
@[simp] theorem probP_const_true {n : ℕ} (p : ℝ) : probP p (fun _ : Fin n → Bool => true) = 1 := by
  unfold probP
  simp [sum_muWeight]

/-- The acceptance probability of the constant `false` function is `0`. -/
@[simp] theorem probP_const_false {n : ℕ} (p : ℝ) : probP p (fun _ : Fin n → Bool => false) = 0 := by
  unfold probP
  simp

/-- `probP p f` is nonnegative for `p ∈ [0, 1]`. -/
theorem probP_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) : 0 ≤ probP p f := by
  unfold probP
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact muWeight_nonneg hp0 hp1 x
  · exact le_rfl

/-- `probP p f ≤ 1` for `p ∈ [0, 1]`. -/
theorem probP_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) : probP p f ≤ 1 := by
  calc probP p f ≤ ∑ x : Fin n → Bool, muWeight p x := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs
        · exact le_rfl
        · exact muWeight_nonneg hp0 hp1 x
    _ = 1 := sum_muWeight p

/-- Complementation law: `probP p (!f) = 1 - probP p f`. -/
theorem probP_not {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → Bool) :
    probP p (fun x => !f x) = 1 - probP p f := by
  have hsum : probP p (fun x => !f x) + probP p f = 1 := by
    unfold probP
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x : Fin n → Bool,
        (if !f x then muWeight p x else 0) + (if f x then muWeight p x else 0) = muWeight p x := by
      intro x
      cases f x <;> simp
    rw [Finset.sum_congr rfl (fun x _ => hpt x), sum_muWeight]
  linarith

/-- Monotonicity of `probP p` with respect to pointwise implication of Boolean functions. -/
theorem probP_mono_fn {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : (Fin n → Bool) → Bool} (hfg : ∀ x, f x = true → g x = true) :
    probP p f ≤ probP p g := by
  unfold probP
  apply Finset.sum_le_sum
  intro x _
  cases hfx : f x
  · cases hgx : g x
    · simp
    · simp [muWeight_nonneg hp0 hp1 x]
  · simp [hfg x hfx]

/-- Exact formula for `muWeight` in terms of Hamming weight: `p^{|x|} (1 - p)^{n - |x|}`. -/
theorem muWeight_eq_pow {n : ℕ} (p : ℝ) (x : Fin n → Bool) :
    muWeight p x = p ^ hammingWeight x * (1 - p) ^ (n - hammingWeight x) := by
  unfold muWeight hammingWeight
  let S : Finset (Fin n) := Finset.univ.filter fun i => x i = true
  have hsplit : (∏ i : Fin n, if x i then p else 1 - p) =
      (∏ i ∈ S, if x i then p else 1 - p) * (∏ i ∈ Sᶜ, if x i then p else 1 - p) := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have h1 : (∏ i ∈ S, if x i then p else 1 - p) = p ^ S.card := by
    have : ∀ i ∈ S, (if x i then p else 1 - p) = p := by
      intro i hi
      simp [(Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
  have h2 : (∏ i ∈ Sᶜ, if x i then p else 1 - p) = (1 - p) ^ (n - S.card) := by
    have : ∀ i ∈ Sᶜ, (if x i then p else 1 - p) = 1 - p := by
      intro i hi
      have hne : x i ≠ true := by
        intro htrue
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, htrue⟩)
      simp [hne]
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rw [h1, h2]

/-- **Boppana's Exact Minterm Width Formula:** Under `μ_p`, the probability that a monotone
conjunction `AND_S` of width `|S|` evaluates to `true` is exactly `p ^ S.card`. -/
theorem probP_andTerm {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    probP p (andTerm S) = p ^ S.card := by
  unfold probP muWeight
  have hterm : ∀ x : Fin n → Bool,
      (if andTerm S x then ∏ i : Fin n, if x i then p else 1 - p else 0) =
      ∏ i : Fin n, if i ∈ S then (if x i then p else 0) else (if x i then p else 1 - p) := by
    intro x
    by_cases h : ∀ i ∈ S, x i = true
    · have ha : andTerm S x = true := decide_eq_true h
      simp only [ha, ↓reduceIte]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp [hi, h i hi]
      · simp [hi]
    · have ha : andTerm S x = false := decide_eq_false h
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      push Not at h
      rcases h with ⟨i₀, hi₀S, hi₀x⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      simp [hi₀S, hi₀x]
  simp_rw [hterm]
  rw [sum_prod_bool (fun i b => if i ∈ S then (if b then p else 0) else (if b then p else 1 - p))]
  have hcongr : (∏ i : Fin n,
      ((if i ∈ S then (if false then p else 0) else (if false then p else 1 - p)) +
       (if i ∈ S then (if true then p else 0) else (if true then p else 1 - p)))) =
      ∏ i : Fin n, if i ∈ S then p else 1 := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 2
  ext i
  simp

/-- **Boppana's Exact Maxterm Width Formula:** Under `μ_p`, the probability that a monotone
disjunction `OR_S` of width `|S|` evaluates to `true` is exactly `1 - (1 - p) ^ S.card`. -/
theorem probP_orClause {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    probP p (orClause S) = 1 - (1 - p) ^ S.card := by
  have hcomp : probP p (fun x => !orClause S x) = (1 - p) ^ S.card := by
    unfold probP muWeight
    have hterm : ∀ x : Fin n → Bool,
        (if !orClause S x then ∏ i : Fin n, if x i then p else 1 - p else 0) =
        ∏ i : Fin n, if i ∈ S then (if x i then 0 else 1 - p) else (if x i then p else 1 - p) := by
      intro x
      by_cases h : ∀ i ∈ S, x i = false
      · have ho : orClause S x = false := by
          unfold orClause
          refine decide_eq_false ?_
          rintro ⟨i, hi, hxi⟩
          rw [h i hi] at hxi
          exact Bool.false_ne_true hxi
        simp only [ho, Bool.not_false, ↓reduceIte]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · simp [hi, h i hi]
        · simp [hi]
      · push Not at h
        rcases h with ⟨i₀, hi₀S, hi₀x⟩
        have htrue : x i₀ = true := by cases hxi : x i₀ <;> simp_all
        have ho : orClause S x = true := by
          unfold orClause
          exact decide_eq_true ⟨i₀, hi₀S, htrue⟩
        simp only [ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        simp [hi₀S, htrue]
    simp_rw [hterm]
    rw [sum_prod_bool (fun i b => if i ∈ S then (if b then 0 else 1 - p) else (if b then p else 1 - p))]
    have hcongr : (∏ i : Fin n,
        ((if i ∈ S then (if false then (0 : ℝ) else 1 - p) else (if false then p else 1 - p)) +
         (if i ∈ S then (if true then (0 : ℝ) else 1 - p) else (if true then p else 1 - p)))) =
        ∏ i : Fin n, if i ∈ S then 1 - p else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi]
    rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2
    ext i
    simp
  have hnot := probP_not p (orClause S)
  linarith

private theorem probP_succ_split {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → Bool) :
    probP p f =
      p * probP p (fun y => f (Fin.cons true y)) +
      (1 - p) * probP p (fun y => f (Fin.cons false y)) := by
  unfold probP
  let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun x => (x 0, Fin.tail x)
      invFun := fun ⟨b, y⟩ => Fin.cons b y
      left_inv := fun x => by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [Fin.tail]
      right_inv := fun ⟨b, y⟩ => by
        ext
        · simp
        · simp [Fin.tail] }
  rw [Fintype.sum_equiv e _ (fun z =>
    if f (Fin.cons z.1 z.2) then muWeight p (Fin.cons z.1 z.2) else 0)
    (fun x => by simp [e])]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hcons : ∀ (b : Bool) (y : Fin n → Bool),
      muWeight p (Fin.cons b y) = (if b then p else 1 - p) * muWeight p y := by
    intro b y
    unfold muWeight
    rw [Fin.prod_univ_succ]
    simp
  simp_rw [hcons, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hf : f (Fin.cons true y) = true <;> simp [hf]
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hf : f (Fin.cons false y) = true <;> simp [hf]

/-- **Monotonicity of `p ↦ probP p f`:** For any monotone Boolean function `f`, the acceptance
probability `probP p f` is nondecreasing on `[0, 1]`. -/
theorem probP_mono_in_p {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : MonotoneFn f)
    {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    probP p f ≤ probP q f := by
  induction n with
  | zero =>
      unfold probP muWeight
      simp
  | succ n ih =>
      have hp1 : p ≤ 1 := le_trans hpq hq1
      have hq0 : 0 ≤ q := le_trans hp0 hpq
      let f₁ : (Fin n → Bool) → Bool := fun y => f (Fin.cons true y)
      let f₀ : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
      have hf₁ : MonotoneFn f₁ := by
        intro x y hxy hx
        apply hf (Fin.cons true x) (Fin.cons true y) _ hx
        intro i
        refine Fin.cases ?_ ?_ i
        · intro _; rfl
        · intro j hi; exact hxy j hi
      have hf₀ : MonotoneFn f₀ := by
        intro x y hxy hx
        apply hf (Fin.cons false x) (Fin.cons false y) _ hx
        intro i
        refine Fin.cases ?_ ?_ i
        · intro hi; exact absurd hi Bool.false_ne_true
        · intro j hi; exact hxy j hi
      have h01 : ∀ y, f₀ y = true → f₁ y = true := by
        intro y hy
        apply hf (Fin.cons false y) (Fin.cons true y) _ hy
        intro i
        refine Fin.cases ?_ ?_ i
        · intro _; rfl
        · intro j hi; exact hi
      have hih₁ : probP p f₁ ≤ probP q f₁ := ih hf₁
      have hih₀ : probP p f₀ ≤ probP q f₀ := ih hf₀
      have hq01 : probP q f₀ ≤ probP q f₁ := probP_mono_fn hq0 hq1 h01
      rw [probP_succ_split p f, probP_succ_split q f]
      have h1 : p * probP p f₁ + (1 - p) * probP p f₀ ≤
          p * probP q f₁ + (1 - p) * probP q f₀ := by
        nlinarith
      have h2 : p * probP q f₁ + (1 - p) * probP q f₀ ≤
          q * probP q f₁ + (1 - q) * probP q f₀ := by
        nlinarith
      linarith

/-! ## Section 4: Biased Monotone Random Restrictions and Exact Threshold Preservation -/

/-- A partial restriction on `n` Boolean variables: `none` leaves the variable free (`*`),
`some false` fixes it to `0`, and `some true` fixes it to `1`. -/
abbrev MonRestrict (n : ℕ) := Fin n → Option Bool

/-- The set of variables left free (`*`) by restriction `ρ`. -/
def MonRestrict.stars {n : ℕ} (ρ : MonRestrict n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i = none

/-- The set of variables fixed to `0` (`false`) by restriction `ρ`. -/
def MonRestrict.zeroVars {n : ℕ} (ρ : MonRestrict n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i = some false

/-- The set of variables fixed to `1` (`true`) by restriction `ρ`. -/
def MonRestrict.oneVars {n : ℕ} (ρ : MonRestrict n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i = some true

/-- Substitute a restriction `ρ` into an input assignment `x : Fin n → Bool`:
fixed coordinates take their restricted value, free coordinates read `x`. -/
def MonRestrict.apply {n : ℕ} (ρ : MonRestrict n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => (ρ i).getD (x i)

/-- Restrict a Boolean function `f` by `ρ`: `(f | ρ)(x) = f(ρ.apply x)`. -/
def MonRestrict.restrictFn {n : ℕ} (ρ : MonRestrict n) (f : (Fin n → Bool) → Bool) :
    (Fin n → Bool) → Bool :=
  fun x => f (ρ.apply x)

/-- The star, zero, and one counts of any restriction sum to `n`. -/
theorem MonRestrict.card_partition {n : ℕ} (ρ : MonRestrict n) :
    ρ.stars.card + ρ.zeroVars.card + ρ.oneVars.card = n := by
  have hd1 : Disjoint ρ.stars ρ.zeroVars := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [MonRestrict.stars, MonRestrict.zeroVars, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi1 hi2
    rw [hi1] at hi2
    simp at hi2
  have hd2 : Disjoint (ρ.stars ∪ ρ.zeroVars) ρ.oneVars := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_union, MonRestrict.stars, MonRestrict.zeroVars, MonRestrict.oneVars,
      Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rcases hi1 with h | h <;> (rw [h] at hi2; simp at hi2)
  have hunion : (ρ.stars ∪ ρ.zeroVars) ∪ ρ.oneVars = Finset.univ := by
    ext i
    simp only [Finset.mem_union, MonRestrict.stars, MonRestrict.zeroVars, MonRestrict.oneVars,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases ρ i with
    | none => exact Or.inl (Or.inl rfl)
    | some b =>
        cases b with
        | false => exact Or.inl (Or.inr rfl)
        | true => exact Or.inr rfl
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion,
    Finset.card_univ, Fintype.card_fin]

/-- Exact Hamming weight decomposition under a restriction `ρ`:
`|ρ.apply x| = |ρ.oneVars| + |{i ∈ ρ.stars | x i = true}|`. -/
theorem MonRestrict.hammingWeight_apply {n : ℕ} (ρ : MonRestrict n) (x : Fin n → Bool) :
    hammingWeight (ρ.apply x) =
      ρ.oneVars.card + (ρ.stars.filter fun i => x i = true).card := by
  unfold hammingWeight
  have hdisj : Disjoint ρ.oneVars (ρ.stars.filter fun i => x i = true) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [MonRestrict.oneVars, MonRestrict.stars, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi1 hi2
    rw [hi1] at hi2
    simp at hi2
  have heq : (Finset.univ.filter fun i => ρ.apply x i = true) =
      ρ.oneVars ∪ (ρ.stars.filter fun i => x i = true) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter]
    simp only [MonRestrict.oneVars, MonRestrict.stars, MonRestrict.apply, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases ρ i with
    | none => simp
    | some b => cases b <;> simp
  rw [heq, Finset.card_union_of_disjoint hdisj]

/-- **Exact Preservation of `Th_k^n` under Monotone Restrictions:**
If `ρ` fixes `c = |ρ.oneVars|` variables to `1` and leaves `S = ρ.stars` free, then
`Th_k^n(ρ.apply x) = true` iff at least `k - c` free variables in `S` are set to `true`. -/
theorem thK_restrict {n k : ℕ} (ρ : MonRestrict n) (x : Fin n → Bool) :
    thK n k (ρ.apply x) =
      decide (k - ρ.oneVars.card ≤ (ρ.stars.filter fun i => x i = true).card) := by
  unfold thK
  rw [MonRestrict.hammingWeight_apply]
  by_cases h : k ≤ ρ.oneVars.card + (ρ.stars.filter fun i => x i = true).card
  · have h' : k - ρ.oneVars.card ≤ (ρ.stars.filter fun i => x i = true).card := by omega
    simp [h, h']
  · have h' : ¬ k - ρ.oneVars.card ≤ (ρ.stars.filter fun i => x i = true).card := by omega
    simp [h, h']

/-- Reindex a restriction `ρ` with `m = |ρ.stars|` free variables along any bijection
`e : Fin m ≃ ρ.stars`, turning `ρ.apply` into an embedding `(Fin m → Bool) → (Fin n → Bool)`. -/
def MonRestrict.embed {n m : ℕ} (ρ : MonRestrict n) (e : Fin m ≃ {i : Fin n // i ∈ ρ.stars})
    (y : Fin m → Bool) : Fin n → Bool :=
  fun i =>
    match h : ρ i with
    | some b => b
    | none => y (e.symm ⟨i, by simp [MonRestrict.stars, h]⟩)

/-- **Exact Threshold Reduction under Reindexed Restrictions:**
Under `ρ.embed e`, `Th_k^n` reduces identically to `Th_{k - |ρ.oneVars|}^m` on `Fin m`. -/
theorem thK_restrict_embed {n m k : ℕ} (ρ : MonRestrict n)
    (e : Fin m ≃ {i : Fin n // i ∈ ρ.stars}) (y : Fin m → Bool) :
    thK n k (ρ.embed e y) = thK m (k - ρ.oneVars.card) y := by
  let x : Fin n → Bool := fun i =>
    if hi : i ∈ ρ.stars then y (e.symm ⟨i, hi⟩) else false
  have hEq : ρ.embed e y = ρ.apply x := by
    funext i
    unfold MonRestrict.embed MonRestrict.apply x
    split
    · next b hρ => simp [hρ]
    · next hρ =>
        have hi : i ∈ ρ.stars := by simp [MonRestrict.stars, hρ]
        simp [hρ, hi]
  rw [hEq, thK_restrict]
  unfold thK hammingWeight
  have hcard : (ρ.stars.filter fun i => x i = true).card =
      (Finset.univ.filter fun j : Fin m => y j = true).card := by
    apply Finset.card_bij (fun i hi => e.symm ⟨i, (Finset.mem_filter.mp hi).1⟩)
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).1
      have h2 := (Finset.mem_filter.mp hi).2
      simp only [x, h1, ↓reduceDIte] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have hsub : (⟨i₁, (Finset.mem_filter.mp hi₁).1⟩ : {i // i ∈ ρ.stars}) =
          ⟨i₂, (Finset.mem_filter.mp hi₂).1⟩ := e.symm.injective heq
      exact congrArg Subtype.val hsub
    · intro j hj
      refine ⟨(e j).1, ?_, by simp⟩
      have hmem : (e j).1 ∈ ρ.stars := (e j).2
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      simp only [x, hmem, ↓reduceDIte]
      have hval : (⟨(e j).1, hmem⟩ : {i // i ∈ ρ.stars}) = e j := by ext; rfl
      rw [hval, Equiv.symm_apply_apply]
      exact (Finset.mem_filter.mp hj).2
  rw [hcard]

mutual
  /-- Restricting a `MonAC0` circuit by `ρ` (replacing fixed variables by constants `0`/`1`). -/
  def MonAC0.restrict {n : ℕ} (ρ : MonRestrict n) : MonAC0 n → MonAC0 n
    | .const b => .const b
    | .var i => match ρ i with | some b => .const b | none => .var i
    | .andGate cs => .andGate (MonAC0.restrictList ρ cs)
    | .orGate cs => .orGate (MonAC0.restrictList ρ cs)

  /-- Restricting a list of `MonAC0` subcircuits by `ρ`. -/
  def MonAC0.restrictList {n : ℕ} (ρ : MonRestrict n) : List (MonAC0 n) → List (MonAC0 n)
    | [] => []
    | c :: cs => c.restrict ρ :: MonAC0.restrictList ρ cs
end

mutual
  /-- Semantic soundness of `MonAC0.restrict`: `(C.restrict ρ).eval x = C.eval (ρ.apply x)`. -/
  theorem MonAC0.eval_restrict {n : ℕ} (ρ : MonRestrict n) :
      (C : MonAC0 n) → (x : Fin n → Bool) → (C.restrict ρ).eval x = C.eval (ρ.apply x)
    | .const _, _ => rfl
    | .var i, x => by cases h : ρ i <;> simp [MonAC0.restrict, MonRestrict.apply, MonAC0.eval, h]
    | .andGate cs, x => MonAC0.evalAnd_restrict ρ cs x
    | .orGate cs, x => MonAC0.evalOr_restrict ρ cs x

  /-- Soundness of `MonAC0.restrictList` under conjunction. -/
  theorem MonAC0.evalAnd_restrict {n : ℕ} (ρ : MonRestrict n) :
      (cs : List (MonAC0 n)) → (x : Fin n → Bool) →
        MonAC0.evalAnd (MonAC0.restrictList ρ cs) x = MonAC0.evalAnd cs (ρ.apply x)
    | [], _ => rfl
    | c :: cs, x => by
        simp only [MonAC0.restrictList, MonAC0.evalAnd,
          MonAC0.eval_restrict ρ c x, MonAC0.evalAnd_restrict ρ cs x]

  /-- Soundness of `MonAC0.restrictList` under disjunction. -/
  theorem MonAC0.evalOr_restrict {n : ℕ} (ρ : MonRestrict n) :
      (cs : List (MonAC0 n)) → (x : Fin n → Bool) →
        MonAC0.evalOr (MonAC0.restrictList ρ cs) x = MonAC0.evalOr cs (ρ.apply x)
    | [], _ => rfl
    | c :: cs, x => by
        simp only [MonAC0.restrictList, MonAC0.evalOr,
          MonAC0.eval_restrict ρ c x, MonAC0.evalOr_restrict ρ cs x]
end

mutual
  /-- Restricting a `MonAC0` circuit preserves its gate count. -/
  theorem MonAC0.gateCount_restrict {n : ℕ} (ρ : MonRestrict n) :
      (C : MonAC0 n) → (C.restrict ρ).gateCount = C.gateCount
    | .const _ => rfl
    | .var i => by cases h : ρ i <;> simp [MonAC0.restrict, MonAC0.gateCount, h]
    | .andGate cs => congrArg (1 + ·) (MonAC0.gateCountList_restrict ρ cs)
    | .orGate cs => congrArg (1 + ·) (MonAC0.gateCountList_restrict ρ cs)

  /-- Restricting a list of `MonAC0` subcircuits preserves its total gate count. -/
  theorem MonAC0.gateCountList_restrict {n : ℕ} (ρ : MonRestrict n) :
      (cs : List (MonAC0 n)) →
        MonAC0.gateCountList (MonAC0.restrictList ρ cs) = MonAC0.gateCountList cs
    | [] => rfl
    | c :: cs => by
        simp only [MonAC0.restrictList, MonAC0.gateCountList,
          MonAC0.gateCount_restrict ρ c, MonAC0.gateCountList_restrict ρ cs]
end

/-- `0`-fixing restriction keeping the first `m` variables free and fixing `i ≥ m` to `0`. -/
def zeroPadRestrict (n m : ℕ) : MonRestrict n :=
  fun i => if i.1 < m then none else some false

/-- Fixing the last `n - m` variables to `0` reduces `Th_k^n` identically to `Th_k^m`
on the first `m` variables. -/
theorem thK_zeroPad_eq {n m k : ℕ} (hmn : m ≤ n) (y : Fin m → Bool) :
    thK n k (fun i : Fin n => if h : i.1 < m then y ⟨i.1, h⟩ else false) = thK m k y := by
  let x : Fin n → Bool := fun i => if h : i.1 < m then y ⟨i.1, h⟩ else false
  unfold thK hammingWeight
  have hcard : (Finset.univ.filter fun i : Fin n => x i = true).card =
      (Finset.univ.filter fun j : Fin m => y j = true).card := by
    apply Finset.card_bij (fun i hi => ⟨i.1, by
      have hx := (Finset.mem_filter.mp hi).2
      by_contra hge
      simp [x, hge] at hx⟩)
    · intro i hi
      have hx := (Finset.mem_filter.mp hi).2
      have hlt : i.1 < m := by
        by_contra hge
        simp [x, hge] at hx
      simp only [x, hlt, ↓reduceDIte] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
    · intro j hj
      refine ⟨⟨j.1, lt_of_lt_of_le j.2 hmn⟩, ?_, by ext; rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [x, j.2, ↓reduceDIte]
      exact (Finset.mem_filter.mp hj).2
  rw [hcard]


/-! ## Section 5: Monotone DNF/CNF, Exact-Count Restriction Spaces, and Decision Trees -/

/-- A monotone DNF on `n` variables, represented as a list of conjunction terms. -/
abbrev MonDNF (n : ℕ) := List (Finset (Fin n))

/-- A monotone CNF on `n` variables, represented as a list of disjunction clauses. -/
abbrev MonCNF (n : ℕ) := List (Finset (Fin n))

/-- Evaluate a monotone DNF `F` on `x`: `true` iff some term `T ∈ F` has all variables `true`. -/
def evalDNF {n : ℕ} (F : MonDNF n) (x : Fin n → Bool) : Bool :=
  F.any fun T => andTerm T x

/-- Evaluate a monotone CNF `F` on `x`: `true` iff every clause `C ∈ F` has a `true` variable. -/
def evalCNF {n : ℕ} (F : MonCNF n) (x : Fin n → Bool) : Bool :=
  F.all fun C => orClause C x

/-- Evaluation of `evalDNF` as an existential statement. -/
theorem evalDNF_eq_true_iff {n : ℕ} (F : MonDNF n) (x : Fin n → Bool) :
    evalDNF F x = true ↔ ∃ T ∈ F, andTerm T x = true := by
  simp [evalDNF]

/-- Evaluation of `evalCNF` as a universal statement. -/
theorem evalCNF_eq_true_iff {n : ℕ} (F : MonCNF n) (x : Fin n → Bool) :
    evalCNF F x = true ↔ ∀ C ∈ F, orClause C x = true := by
  simp [evalCNF]

/-- Every monotone DNF computes a monotone Boolean function. -/
theorem evalDNF_monotone {n : ℕ} (F : MonDNF n) : MonotoneFn (evalDNF F) := by
  intro x y hxy hx
  rw [evalDNF_eq_true_iff] at hx ⊢
  rcases hx with ⟨T, hTF, hT⟩
  refine ⟨T, hTF, ?_⟩
  unfold andTerm at hT ⊢
  simp only [decide_eq_true_eq] at hT ⊢
  intro i hi
  exact hxy i (hT i hi)

/-- Every monotone CNF computes a monotone Boolean function. -/
theorem evalCNF_monotone {n : ℕ} (F : MonCNF n) : MonotoneFn (evalCNF F) := by
  intro x y hxy hx
  rw [evalCNF_eq_true_iff] at hx ⊢
  intro C hCF
  have hC := hx C hCF
  unfold orClause at hC ⊢
  simp only [decide_eq_true_eq] at hC ⊢
  rcases hC with ⟨i, hi, hxi⟩
  exact ⟨i, hi, hxy i hxi⟩


/-- De Morgan duality relating monotone DNF evaluation to negated-input monotone CNF evaluation. -/
theorem evalDNF_eq_not_evalCNF_not {N : ℕ} (F : MonDNF N) (x : Fin N → Bool) :
    evalDNF F x = !evalCNF F (fun i => !x i) := by
  apply Bool.eq_iff_iff.mpr
  rw [evalDNF_eq_true_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨T, hTF, hT⟩
    cases hval : evalCNF F (fun i => !x i)
    · rfl
    · have hcl := (evalCNF_eq_true_iff F _).mp hval T hTF
      unfold orClause at hcl
      obtain ⟨i, hiT, hnot⟩ := of_decide_eq_true hcl
      unfold andTerm at hT
      have htrue := of_decide_eq_true hT i hiT
      simp only [htrue, Bool.not_true] at hnot
      exact Bool.noConfusion hnot
  · intro hfalse
    have hnotall : ¬ ∀ T ∈ F, orClause T (fun i => !x i) = true := by
      intro hall
      have := (evalCNF_eq_true_iff F _).mpr hall
      rw [hfalse] at this
      exact Bool.false_ne_true this
    push Not at hnotall
    rcases hnotall with ⟨T, hTF, hTfalse⟩
    refine ⟨T, hTF, decide_eq_true (fun i hi => ?_)⟩
    cases hxi : x i
    · exfalso
      apply hTfalse
      exact decide_eq_true ⟨i, hi, by simp [hxi]⟩
    · rfl


/-! ### Exact-Count Balanced Restriction Space and Trimming Bounds -/

/-- The finite set of all restrictions on `Fin N` with exactly `M` free variables (`*`),
`a` variables fixed to `0`, and `b` variables fixed to `1`. -/
def ResSpace (N M a b : ℕ) : Finset (MonRestrict N) :=
  Finset.univ.filter fun ρ =>
    ρ.stars.card = M ∧ ρ.zeroVars.card = a ∧ ρ.oneVars.card = b

/-- Bit-flip duality on restrictions: swaps `some false ↔ some true` while keeping `none`. -/
def flipRestrict {N : ℕ} (ρ : MonRestrict N) : MonRestrict N :=
  fun i => (ρ i).map Bool.not

/-- `flipRestrict` is an involution. -/
@[simp] theorem flipRestrict_involutive {N : ℕ} (ρ : MonRestrict N) :
    flipRestrict (flipRestrict ρ) = ρ := by
  funext i
  unfold flipRestrict
  cases ρ i <;> simp

/-- `flipRestrict` preserves `stars` and swaps `zeroVars` with `oneVars`. -/
theorem flipRestrict_sets {N : ℕ} (ρ : MonRestrict N) :
    (flipRestrict ρ).stars = ρ.stars ∧
    (flipRestrict ρ).zeroVars = ρ.oneVars ∧
    (flipRestrict ρ).oneVars = ρ.zeroVars := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i
    simp only [MonRestrict.stars, MonRestrict.zeroVars, MonRestrict.oneVars,
      flipRestrict, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hρ : ρ i with
    | none => simp [hρ]
    | some b => cases b <;> simp [hρ]

/-- Exact cardinality of `ResSpace N M a b` when `M + a + b = N`:
`|(ResSpace N M a b)| = N.choose a * (N - a).choose b`. -/
theorem card_resSpace {N M a b : ℕ} (hsum : M + a + b = N) :
    (ResSpace N M a b).card = N.choose a * (N - a).choose b := by
  let pairs : Finset (Σ Z : Finset (Fin N), Finset (Fin N)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard a).sigma fun Z => Zᶜ.powersetCard b
  have hbij : (ResSpace N M a b).card = pairs.card := by
    apply Finset.card_bij (fun ρ _ => ⟨ρ.zeroVars, ρ.oneVars⟩)
    · intro ρ hρ
      rw [ResSpace, Finset.mem_filter] at hρ
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hρ.2.2.1⟩, ?_, hρ.2.2.2⟩
      intro i hi
      rw [Finset.mem_compl]
      intro hiZ
      have h1 : ρ i = some true := (Finset.mem_filter.mp hi).2
      have h0 : ρ i = some false := (Finset.mem_filter.mp hiZ).2
      rw [h1] at h0
      simp at h0
    · intro ρ₁ _ ρ₂ _ heq
      have hZ : ρ₁.zeroVars = ρ₂.zeroVars := congrArg Sigma.fst heq
      have hO : ρ₁.oneVars = ρ₂.oneVars := by
        have := congrArg Sigma.snd heq
        exact this
      funext i
      cases h1 : ρ₁ i with
      | none =>
          cases h2 : ρ₂ i with
          | none => rfl
          | some b₂ =>
              cases b₂
              · have : i ∈ ρ₂.zeroVars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                rw [← hZ] at this
                have := (Finset.mem_filter.mp this).2
                rw [h1] at this; simp at this
              · have : i ∈ ρ₂.oneVars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                rw [← hO] at this
                have := (Finset.mem_filter.mp this).2
                rw [h1] at this; simp at this
      | some b₁ =>
          cases b₁
          · have : i ∈ ρ₁.zeroVars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            rw [hZ] at this
            exact (Finset.mem_filter.mp this).2.symm
          · have : i ∈ ρ₁.oneVars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            rw [hO] at this
            exact (Finset.mem_filter.mp this).2.symm
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨_, hZc⟩, hOZc, hOc⟩
      let ρ : MonRestrict N := fun i =>
        if i ∈ p.1 then some false else if i ∈ p.2 then some true else none
      have hρZ : ρ.zeroVars = p.1 := by
        ext i
        simp only [MonRestrict.zeroVars, Finset.mem_filter, Finset.mem_univ, true_and, ρ]
        by_cases hi1 : i ∈ p.1
        · simp [hi1]
        · by_cases hi2 : i ∈ p.2 <;> simp [hi1, hi2]
      have hρO : ρ.oneVars = p.2 := by
        ext i
        simp only [MonRestrict.oneVars, Finset.mem_filter, Finset.mem_univ, true_and, ρ]
        by_cases hi1 : i ∈ p.1
        · have hi2 : i ∉ p.2 := fun h => (Finset.mem_compl.mp (hOZc h)) hi1
          simp [hi1, hi2]
        · by_cases hi2 : i ∈ p.2 <;> simp [hi1, hi2]
      have hpart := ρ.card_partition
      rw [hρZ, hρO, hZc, hOc] at hpart
      have hρS : ρ.stars.card = M := by omega
      refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρS, hρZ ▸ hZc, hρO ▸ hOc⟩, ?_⟩
      ext <;> simp [hρZ, hρO]
  rw [hbij, Finset.card_sigma]
  have hinner : ∀ Z ∈ (Finset.univ : Finset (Fin N)).powersetCard a,
      (Zᶜ.powersetCard b).card = (N - a).choose b := by
    intro Z hZ
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hZ).2]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Symmetry of `ResSpace` under swapping `zeroVars` and `oneVars` (`flipRestrict`). -/
theorem card_resSpace_symm (N M a b : ℕ) :
    (ResSpace N M a b).card = (ResSpace N M b a).card := by
  apply Finset.card_bij (fun ρ _ => flipRestrict ρ)
  · intro ρ hρ
    rw [ResSpace, Finset.mem_filter] at hρ ⊢
    obtain ⟨hs, hz, ho⟩ := flipRestrict_sets ρ
    exact ⟨Finset.mem_univ _, by rw [hs]; exact hρ.2.1,
      by rw [hz]; exact hρ.2.2.2, by rw [ho]; exact hρ.2.2.1⟩
  · intro ρ₁ _ ρ₂ _ heq
    have := congrArg flipRestrict heq
    simpa using this
  · intro ρ hρ
    rw [ResSpace, Finset.mem_filter] at hρ
    obtain ⟨hs, hz, ho⟩ := flipRestrict_sets ρ
    refine ⟨flipRestrict ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [hs]; exact hρ.2.1, by rw [hz]; exact hρ.2.2.2, by rw [ho]; exact hρ.2.2.1⟩,
      flipRestrict_involutive ρ⟩

private theorem asc_prod_ge_pow (a s : ℕ) :
    (a + 1) ^ s ≤ (a + s).descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
      have h1 : (a + (s + 1)).descFactorial (s + 1) =
          (a + s + 1) * (a + s).descFactorial s := by
        rw [show a + (s + 1) = (a + s) + 1 by omega, Nat.succ_descFactorial_succ]
      rw [h1, pow_succ']
      exact Nat.mul_le_mul (by omega) ih

private theorem descFactorial_le_pow (M s : ℕ) :
    M.descFactorial s ≤ M ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le M s) ih

private theorem descFactorial_mul_sub_factorial {n s : ℕ} (hs : s ≤ n) :
    n.descFactorial s * (n - s).factorial = n.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm s.factorial (n.choose s)]
  exact Nat.choose_mul_factorial_mul_factorial hs

/-- **Exact Factorial-Ratio Step Bound on `ResSpace`:**
When `M + a + b = N` and `s ≤ M`,
`|ResSpace N (M - s) (a + s) b| * (a + 1) ^ s ≤ |ResSpace N M a b| * M ^ s`. -/
theorem card_resSpace_step_mul {N M a b s : ℕ} (hsum : M + a + b = N) (hs : s ≤ M) :
    (ResSpace N (M - s) (a + s) b).card * (a + 1) ^ s ≤ (ResSpace N M a b).card * M ^ s := by
  rw [card_resSpace (by omega), card_resSpace hsum]
  have hpos : 0 < (M - s).factorial * a.factorial * b.factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have h1 : N.choose (a + s) * (N - (a + s)).choose b *
      ((M - s).factorial * (a + s).factorial * b.factorial) = N.factorial := by
    have ha_le : a + s ≤ N := by omega
    have hb_le : b ≤ N - (a + s) := by omega
    calc N.choose (a + s) * (N - (a + s)).choose b *
          ((M - s).factorial * (a + s).factorial * b.factorial)
        = (N.choose (a + s) * (a + s).factorial) *
          ((N - (a + s)).choose b * b.factorial * (M - s).factorial) := by ring
      _ = (N.choose (a + s) * (a + s).factorial) * (N - (a + s)).factorial := by
          have hc := Nat.choose_mul_factorial_mul_factorial hb_le
          have hsub : N - (a + s) - b = M - s := by omega
          rw [hsub] at hc
          rw [hc]
      _ = N.factorial := by
          exact Nat.choose_mul_factorial_mul_factorial ha_le
  have h2 : N.choose a * (N - a).choose b *
      (M.factorial * a.factorial * b.factorial) = N.factorial := by
    have ha_le : a ≤ N := by omega
    have hb_le : b ≤ N - a := by omega
    calc N.choose a * (N - a).choose b * (M.factorial * a.factorial * b.factorial)
        = (N.choose a * a.factorial) * ((N - a).choose b * b.factorial * M.factorial) := by ring
      _ = (N.choose a * a.factorial) * (N - a).factorial := by
          have hc := Nat.choose_mul_factorial_mul_factorial hb_le
          have hsub : N - a - b = M := by omega
          rw [hsub] at hc
          rw [hc]
      _ = N.factorial := by
          exact Nat.choose_mul_factorial_mul_factorial ha_le
  have hfM : M.factorial = M.descFactorial s * (M - s).factorial :=
    (descFactorial_mul_sub_factorial hs).symm
  have hfa : (a + s).factorial = (a + s).descFactorial s * a.factorial := by
    have h := (descFactorial_mul_sub_factorial (show s ≤ a + s by omega)).symm
    rwa [Nat.add_sub_cancel] at h
  have heq : N.choose (a + s) * (N - (a + s)).choose b * (a + s).descFactorial s =
      N.choose a * (N - a).choose b * M.descFactorial s := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc N.choose (a + s) * (N - (a + s)).choose b * (a + s).descFactorial s *
          ((M - s).factorial * a.factorial * b.factorial)
        = N.choose (a + s) * (N - (a + s)).choose b *
          ((M - s).factorial * ((a + s).descFactorial s * a.factorial) * b.factorial) := by ring
      _ = N.factorial := by rw [← hfa]; exact h1
      _ = N.choose a * (N - a).choose b * (M.factorial * a.factorial * b.factorial) := h2.symm
      _ = N.choose a * (N - a).choose b * M.descFactorial s *
          ((M - s).factorial * a.factorial * b.factorial) := by rw [hfM]; ring
  calc N.choose (a + s) * (N - (a + s)).choose b * (a + 1) ^ s
      ≤ N.choose (a + s) * (N - (a + s)).choose b * (a + s).descFactorial s :=
        Nat.mul_le_mul_left _ (asc_prod_ge_pow a s)
    _ = N.choose a * (N - a).choose b * M.descFactorial s := heq
    _ ≤ N.choose a * (N - a).choose b * M ^ s :=
        Nat.mul_le_mul_left _ (descFactorial_le_pow M s)

private theorem hypergeom_ratio_five_four {N b t : ℕ} (hbN : b ≤ N) (h54 : 5 * (N - b) ≤ 4 * N)
    (ht : t ≤ N - b) :
    5 ^ t * (N - t).choose b ≤ 4 ^ t * N.choose b := by
  have hdesc_le : 5 ^ t * (N - b).descFactorial t ≤ 4 ^ t * N.descFactorial t := by
    induction t with
    | zero => simp
    | succ t ih =>
        have ih' := ih (by omega)
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ']
        have hstep : 5 * (N - b - t) ≤ 4 * (N - t) := by
          have hN0 : 0 < N := by omega
          have hmul : 5 * (N - b - t) * N ≤ 4 * (N - t) * N := by
            have hcross : (N - b - t) * N ≤ (N - b) * (N - t) := by
              have h1 : t ≤ N - b := by omega
              have h2 : t ≤ N := by omega
              zify [h1, hbN, h2]
              nlinarith
            calc 5 * (N - b - t) * N
                = 5 * ((N - b - t) * N) := by ring
              _ ≤ 5 * ((N - b) * (N - t)) := Nat.mul_le_mul_left 5 hcross
              _ = 5 * (N - b) * (N - t) := by ring
              _ ≤ 4 * N * (N - t) := Nat.mul_le_mul_right _ h54
              _ = 4 * (N - t) * N := by ring
          exact Nat.le_of_mul_le_mul_right hmul hN0
        calc 5 * 5 ^ t * ((N - b - t) * (N - b).descFactorial t)
            = (5 * (N - b - t)) * (5 ^ t * (N - b).descFactorial t) := by ring
          _ ≤ (4 * (N - t)) * (4 ^ t * N.descFactorial t) := Nat.mul_le_mul hstep ih'
          _ = 4 * 4 ^ t * ((N - t) * N.descFactorial t) := by ring
  have hNb : b ≤ N - t := by omega
  have hdesc_id : (N - t).choose b * N.descFactorial t = N.choose b * (N - b).descFactorial t := by
    have hpos : 0 < b.factorial * (N - t - b).factorial * (N - t).factorial :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 : (N - t).choose b * b.factorial * (N - t - b).factorial = (N - t).factorial :=
      Nat.choose_mul_factorial_mul_factorial hNb
    have h2 : N.choose b * b.factorial * (N - b).factorial = N.factorial :=
      Nat.choose_mul_factorial_mul_factorial hbN
    have h3 : N.descFactorial t * (N - t).factorial = N.factorial :=
      descFactorial_mul_sub_factorial (by omega)
    have h4 : (N - b).descFactorial t * (N - b - t).factorial = (N - b).factorial :=
      descFactorial_mul_sub_factorial ht
    have hsub : N - b - t = N - t - b := by omega
    rw [hsub] at h4
    calc (N - t).choose b * N.descFactorial t *
          (b.factorial * (N - t - b).factorial * (N - t).factorial)
        = ((N - t).choose b * b.factorial * (N - t - b).factorial) *
          (N.descFactorial t * (N - t).factorial) := by ring
      _ = (N - t).factorial * N.factorial := by rw [h1, h3]
      _ = (N - t).factorial * (N.choose b * b.factorial * (N - b).factorial) := by rw [h2]
      _ = (N - t).factorial * (N.choose b * b.factorial *
          ((N - b).descFactorial t * (N - t - b).factorial)) := by rw [h4]
      _ = N.choose b * (N - b).descFactorial t *
          (b.factorial * (N - t - b).factorial * (N - t).factorial) := by ring
  have hNpos : 0 < N.descFactorial t := Nat.descFactorial_pos.mpr (by omega)
  apply Nat.le_of_mul_le_mul_right _ hNpos
  calc 5 ^ t * (N - t).choose b * N.descFactorial t
      = 5 ^ t * ((N - t).choose b * N.descFactorial t) := by ring
    _ = 5 ^ t * (N.choose b * (N - b).descFactorial t) := by rw [hdesc_id]
    _ = N.choose b * (5 ^ t * (N - b).descFactorial t) := by ring
    _ ≤ N.choose b * (4 ^ t * N.descFactorial t) := Nat.mul_le_mul_left _ hdesc_le
    _ = 4 ^ t * N.choose b * N.descFactorial t := by ring

/-- **Hypergeometric Bottom-OR Trimming Bound on `ResSpace`:**
If `5 * (N - b) ≤ 4 * N` and `t ≤ W.card`, then at most a `(4 / 5) ^ t` fraction of
restrictions in `ResSpace N M a b` fail to set any variable of `W` to `1`. -/
theorem card_resSpace_avoid_oneVars_le {N M a b t : ℕ} (hsum : M + a + b = N)
    (h54 : 5 * (N - b) ≤ 4 * N) (W : Finset (Fin N)) (hWt : t ≤ W.card) :
    5 ^ t * ((ResSpace N M a b).filter fun ρ => Disjoint W ρ.oneVars).card ≤
      4 ^ t * (ResSpace N M a b).card := by
  by_cases htb : t ≤ N - b
  · obtain ⟨W₀, hW₀sub, hW₀card⟩ := Finset.exists_subset_card_eq hWt
    have hsub : ((ResSpace N M a b).filter fun ρ => Disjoint W ρ.oneVars) ⊆
        ((ResSpace N M a b).filter fun ρ => Disjoint W₀ ρ.oneVars) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ ⊢
      exact ⟨hρ.1, Finset.disjoint_of_subset_left hW₀sub hρ.2⟩
    let pairs : Finset (Σ O : Finset (Fin N), Finset (Fin N)) :=
      (W₀ᶜ.powersetCard b).sigma fun O => Oᶜ.powersetCard a
    have hle_pairs : ((ResSpace N M a b).filter fun ρ => Disjoint W₀ ρ.oneVars).card ≤
        pairs.card := by
      apply Finset.card_le_card_of_injOn (fun ρ => ⟨ρ.oneVars, ρ.zeroVars⟩)
      · intro ρ hρ
        simp only [Finset.mem_coe, Finset.mem_filter, ResSpace, pairs, Finset.mem_sigma,
          Finset.mem_powersetCard] at hρ ⊢
        refine ⟨⟨?_, hρ.1.2.2.2⟩, ?_, hρ.1.2.2.1⟩
        · intro i hi
          rw [Finset.mem_compl]
          exact Finset.disjoint_right.mp hρ.2 hi
        · intro i hi
          rw [Finset.mem_compl]
          intro hiO
          have h0 := (Finset.mem_filter.mp hi).2
          have h1 := (Finset.mem_filter.mp hiO).2
          rw [h0] at h1; simp at h1
      · intro ρ₁ _ ρ₂ _ heq
        have hO : ρ₁.oneVars = ρ₂.oneVars := congrArg Sigma.fst heq
        have hZ : ρ₁.zeroVars = ρ₂.zeroVars := by
          have := congrArg Sigma.snd heq; exact this
        funext i
        cases h1 : ρ₁ i with
        | none =>
            cases h2 : ρ₂ i with
            | none => rfl
            | some b₂ =>
                cases b₂
                · have : i ∈ ρ₂.zeroVars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                  rw [← hZ] at this
                  have := (Finset.mem_filter.mp this).2
                  rw [h1] at this; simp at this
                · have : i ∈ ρ₂.oneVars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
                  rw [← hO] at this
                  have := (Finset.mem_filter.mp this).2
                  rw [h1] at this; simp at this
        | some b₁ =>
            cases b₁
            · have : i ∈ ρ₁.zeroVars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
              rw [hZ] at this
              exact (Finset.mem_filter.mp this).2.symm
            · have : i ∈ ρ₁.oneVars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
              rw [hO] at this
              exact (Finset.mem_filter.mp this).2.symm
    have hpairs_card : pairs.card = (N - t).choose b * (N - b).choose a := by
      rw [Finset.card_sigma]
      have hinner : ∀ O ∈ W₀ᶜ.powersetCard b, (Oᶜ.powersetCard a).card = (N - b).choose a := by
        intro O hO
        rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hO).2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_compl, Fintype.card_fin, hW₀card, smul_eq_mul]
    have htotal : (ResSpace N M a b).card = N.choose b * (N - b).choose a := by
      rw [card_resSpace_symm, card_resSpace (by omega)]
    calc 5 ^ t * ((ResSpace N M a b).filter fun ρ => Disjoint W ρ.oneVars).card
        ≤ 5 ^ t * ((ResSpace N M a b).filter fun ρ => Disjoint W₀ ρ.oneVars).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ 5 ^ t * pairs.card := Nat.mul_le_mul_left _ hle_pairs
      _ = (5 ^ t * (N - t).choose b) * (N - b).choose a := by rw [hpairs_card]; ring
      _ ≤ (4 ^ t * N.choose b) * (N - b).choose a :=
          Nat.mul_le_mul_right _ (hypergeom_ratio_five_four (by omega) h54 htb)
      _ = 4 ^ t * (ResSpace N M a b).card := by rw [htotal]; ring
  · have hempty : ((ResSpace N M a b).filter fun ρ => Disjoint W ρ.oneVars) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ρ hρ
      rw [Finset.mem_filter, ResSpace, Finset.mem_filter] at hρ
      have hcard := Finset.card_union_of_disjoint hρ.2
      have hle : (W ∪ ρ.oneVars).card ≤ N := by
        calc (W ∪ ρ.oneVars).card ≤ (Finset.univ : Finset (Fin N)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = N := Fintype.card_fin N
      omega
    rw [hempty, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-- **Hypergeometric Bottom-AND Trimming Bound on `ResSpace`:**
Exact dual of `card_resSpace_avoid_oneVars_le` for variables fixed to `0`. -/
theorem card_resSpace_avoid_zeroVars_le {N M a b t : ℕ} (hsum : M + a + b = N)
    (h54 : 5 * (N - a) ≤ 4 * N) (W : Finset (Fin N)) (hWt : t ≤ W.card) :
    5 ^ t * ((ResSpace N M a b).filter fun ρ => Disjoint W ρ.zeroVars).card ≤
      4 ^ t * (ResSpace N M a b).card := by
  have hbij : ((ResSpace N M a b).filter fun ρ => Disjoint W ρ.zeroVars).card =
      ((ResSpace N M b a).filter fun ρ => Disjoint W ρ.oneVars).card := by
    apply Finset.card_bij (fun ρ _ => flipRestrict ρ)
    · intro ρ hρ
      rw [Finset.mem_filter, ResSpace, Finset.mem_filter] at hρ ⊢
      obtain ⟨hs, hz, ho⟩ := flipRestrict_sets ρ
      exact ⟨⟨Finset.mem_univ _, by rw [hs]; exact hρ.1.2.1,
        by rw [hz]; exact hρ.1.2.2.2, by rw [ho]; exact hρ.1.2.2.1⟩, by rw [ho]; exact hρ.2⟩
    · intro ρ₁ _ ρ₂ _ heq
      have := congrArg flipRestrict heq
      simpa using this
    · intro ρ hρ
      rw [Finset.mem_filter, ResSpace, Finset.mem_filter] at hρ
      obtain ⟨hs, hz, ho⟩ := flipRestrict_sets ρ
      refine ⟨flipRestrict ρ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hs]; exact hρ.1.2.1, by rw [hz]; exact hρ.1.2.2.2, by rw [ho]; exact hρ.1.2.2.1⟩,
        by rw [hz]; exact hρ.2⟩, flipRestrict_involutive ρ⟩
  rw [hbij, card_resSpace_symm]
  exact card_resSpace_avoid_oneVars_le (by omega) h54 W hWt

/-! ### Monotone Decision Trees and Canonical DNF/CNF Extraction -/

/-- Boolean decision tree on `n` variables. -/
inductive DecTree (n : ℕ) where
  | leaf : Bool → DecTree n
  | branch : Fin n → DecTree n → DecTree n → DecTree n

/-- Evaluate a decision tree `T` on input `x : Fin n → Bool`. -/
def DecTree.eval {n : ℕ} : DecTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .branch i lo hi, x => if x i then hi.eval x else lo.eval x

/-- Depth (height) of a decision tree (`0` for leaves). -/
def DecTree.depth {n : ℕ} : DecTree n → ℕ
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Collect positive-branch variable sets along all reachable `true`-leaves of a decision tree. -/
def DecTree.posTerms {n : ℕ} :
    DecTree n → Finset (Fin n) → Finset (Fin n) → List (Finset (Fin n))
  | .leaf false, _, _ => []
  | .leaf true, P, _ => [P]
  | .branch i lo hi, P, N =>
      (if i ∈ P then [] else lo.posTerms P (insert i N)) ++
      (if i ∈ N then [] else hi.posTerms (insert i P) N)

/-- Collect negative-branch variable sets along all reachable `false`-leaves of a decision tree. -/
def DecTree.negClauses {n : ℕ} :
    DecTree n → Finset (Fin n) → Finset (Fin n) → List (Finset (Fin n))
  | .leaf true, _, _ => []
  | .leaf false, _, N => [N]
  | .branch i lo hi, P, N =>
      (if i ∈ P then [] else lo.negClauses P (insert i N)) ++
      (if i ∈ N then [] else hi.negClauses (insert i P) N)

private theorem posTerms_card_le {n : ℕ} (T : DecTree n) :
    ∀ (P N : Finset (Fin n)), ∀ S ∈ T.posTerms P N, S.card ≤ P.card + T.depth := by
  induction T with
  | leaf b =>
      intro P N S hS
      cases b
      · simp [DecTree.posTerms] at hS
      · simp only [DecTree.posTerms, List.mem_singleton] at hS
        subst hS
        simp [DecTree.depth]
  | branch i lo hi ihLo ihHi =>
      intro P N S hS
      simp only [DecTree.posTerms, List.mem_append] at hS
      rcases hS with h1 | h2
      · split_ifs at h1 with hiP
        · simp at h1
        · have := ihLo P (insert i N) S h1
          simp only [DecTree.depth]
          omega
      · split_ifs at h2 with hiN
        · simp at h2
        · have hcard := ihHi (insert i P) N S h2
          have hins := Finset.card_insert_le i P
          simp only [DecTree.depth]
          omega

private theorem negClauses_card_le {n : ℕ} (T : DecTree n) :
    ∀ (P N : Finset (Fin n)), ∀ S ∈ T.negClauses P N, S.card ≤ N.card + T.depth := by
  induction T with
  | leaf b =>
      intro P N S hS
      cases b
      · simp only [DecTree.negClauses, List.mem_singleton] at hS
        subst hS
        simp [DecTree.depth]
      · simp [DecTree.negClauses] at hS
  | branch i lo hi ihLo ihHi =>
      intro P N S hS
      simp only [DecTree.negClauses, List.mem_append] at hS
      rcases hS with h1 | h2
      · split_ifs at h1 with hiP
        · simp at h1
        · have hcard := ihLo P (insert i N) S h1
          have hins := Finset.card_insert_le i N
          simp only [DecTree.depth]
          omega
      · split_ifs at h2 with hiN
        · simp at h2
        · have := ihHi (insert i P) N S h2
          simp only [DecTree.depth]
          omega

private theorem posTerms_sound {n : ℕ} (T : DecTree n) (f : (Fin n → Bool) → Bool)
    (hf : MonotoneFn f) :
    ∀ (P N : Finset (Fin n)), Disjoint P N →
      (∀ y, (∀ v ∈ P, y v = true) → (∀ v ∈ N, y v = false) → T.eval y = f y) →
      ∀ S ∈ T.posTerms P N, ∀ x, andTerm S x = true → f x = true := by
  induction T with
  | leaf b =>
      intro P N hdisj hagree S hS x hx
      cases b
      · simp [DecTree.posTerms] at hS
      · simp only [DecTree.posTerms, List.mem_singleton] at hS
        subst hS
        have hind : f (indicator S) = true := by
          rw [← hagree (indicator S)]
          · rfl
          · intro v hv; unfold indicator; exact decide_eq_true hv
          · intro v hv; unfold indicator
            exact decide_eq_false (Finset.disjoint_right.mp hdisj hv)
        apply hf (indicator S) x _ hind
        intro i hi
        unfold indicator at hi
        exact of_decide_eq_true hx i (of_decide_eq_true hi)
  | branch i lo hi ihLo ihHi =>
      intro P N hdisj hagree S hS x hx
      simp only [DecTree.posTerms, List.mem_append] at hS
      rcases hS with h1 | h2
      · split_ifs at h1 with hiP
        · simp at h1
        · apply ihLo P (insert i N) (Finset.disjoint_insert_right.mpr ⟨hiP, hdisj⟩) _ S h1 x hx
          intro y hyP hyN
          have hyi : y i = false := hyN i (Finset.mem_insert_self i N)
          have h := hagree y hyP (fun v hv => hyN v (Finset.mem_insert_of_mem hv))
          simpa [DecTree.eval, hyi] using h
      · split_ifs at h2 with hiN
        · simp at h2
        · apply ihHi (insert i P) N (Finset.disjoint_insert_left.mpr ⟨hiN, hdisj⟩) _ S h2 x hx
          intro y hyP hyN
          have hyi : y i = true := hyP i (Finset.mem_insert_self i P)
          have h := hagree y (fun v hv => hyP v (Finset.mem_insert_of_mem hv)) hyN
          simpa [DecTree.eval, hyi] using h

private theorem posTerms_complete {n : ℕ} (T : DecTree n) :
    ∀ (P N : Finset (Fin n)) (x : Fin n → Bool),
      (∀ v ∈ P, x v = true) → (∀ v ∈ N, x v = false) →
      T.eval x = true → ∃ S ∈ T.posTerms P N, andTerm S x = true := by
  induction T with
  | leaf b =>
      intro P N x hxP _ hT
      cases b
      · simp [DecTree.eval] at hT
      · refine ⟨P, by simp [DecTree.posTerms], ?_⟩
        unfold andTerm
        exact decide_eq_true hxP
  | branch i lo hi ihLo ihHi =>
      intro P N x hxP hxN hT
      cases hxi : x i
      · have hiP : i ∉ P := fun h => by rw [hxP i h] at hxi; exact Bool.noConfusion hxi
        have hlo : lo.eval x = true := by simpa [DecTree.eval, hxi] using hT
        obtain ⟨S, hS, hSx⟩ := ihLo P (insert i N) x hxP
          (fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvN
            · exact hxi
            · exact hxN v hvN) hlo
        refine ⟨S, ?_, hSx⟩
        simp [DecTree.posTerms, hiP, hS]
      · have hiN : i ∉ N := fun h => by rw [hxN i h] at hxi; exact Bool.noConfusion hxi
        have hhi : hi.eval x = true := by simpa [DecTree.eval, hxi] using hT
        obtain ⟨S, hS, hSx⟩ := ihHi (insert i P) N x
          (fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvP
            · exact hxi
            · exact hxP v hvP) hxN hhi
        refine ⟨S, ?_, hSx⟩
        simp [DecTree.posTerms, hiN, hS]

private theorem negClauses_sound {n : ℕ} (T : DecTree n) (f : (Fin n → Bool) → Bool)
    (hf : MonotoneFn f) :
    ∀ (P N : Finset (Fin n)), Disjoint P N →
      (∀ y, (∀ v ∈ P, y v = true) → (∀ v ∈ N, y v = false) → T.eval y = f y) →
      ∀ S ∈ T.negClauses P N, ∀ x, orClause S x = false → f x = false := by
  induction T with
  | leaf b =>
      intro P N hdisj hagree S hS x hx
      cases b
      · simp only [DecTree.negClauses, List.mem_singleton] at hS
        subst hS
        have hco : f (coIndicator S) = false := by
          rw [← hagree (coIndicator S)]
          · rfl
          · intro v hv; unfold coIndicator
            exact decide_eq_true (Finset.disjoint_left.mp hdisj hv)
          · intro v hv; unfold coIndicator
            exact decide_eq_false (not_not.mpr hv)
        cases hfx : f x
        · rfl
        · have hle : BoolLe x (coIndicator S) := by
            intro i hxi
            unfold coIndicator
            refine decide_eq_true ?_
            intro hiS
            have htrue : orClause S x = true := decide_eq_true ⟨i, hiS, hxi⟩
            rw [htrue] at hx
            exact Bool.false_ne_true hx.symm
          have htrue := hf x (coIndicator S) hle hfx
          rw [hco] at htrue
          exact absurd htrue Bool.false_ne_true
      · simp [DecTree.negClauses] at hS
  | branch i lo hi ihLo ihHi =>
      intro P N hdisj hagree S hS x hx
      simp only [DecTree.negClauses, List.mem_append] at hS
      rcases hS with h1 | h2
      · split_ifs at h1 with hiP
        · simp at h1
        · apply ihLo P (insert i N) (Finset.disjoint_insert_right.mpr ⟨hiP, hdisj⟩) _ S h1 x hx
          intro y hyP hyN
          have hyi : y i = false := hyN i (Finset.mem_insert_self i N)
          have h := hagree y hyP (fun v hv => hyN v (Finset.mem_insert_of_mem hv))
          simpa [DecTree.eval, hyi] using h
      · split_ifs at h2 with hiN
        · simp at h2
        · apply ihHi (insert i P) N (Finset.disjoint_insert_left.mpr ⟨hiN, hdisj⟩) _ S h2 x hx
          intro y hyP hyN
          have hyi : y i = true := hyP i (Finset.mem_insert_self i P)
          have h := hagree y (fun v hv => hyP v (Finset.mem_insert_of_mem hv)) hyN
          simpa [DecTree.eval, hyi] using h

private theorem negClauses_complete {n : ℕ} (T : DecTree n) :
    ∀ (P N : Finset (Fin n)) (x : Fin n → Bool),
      (∀ v ∈ P, x v = true) → (∀ v ∈ N, x v = false) →
      T.eval x = false → ∃ S ∈ T.negClauses P N, orClause S x = false := by
  induction T with
  | leaf b =>
      intro P N x _ hxN hT
      cases b
      · refine ⟨N, by simp [DecTree.negClauses], ?_⟩
        unfold orClause
        refine decide_eq_false ?_
        rintro ⟨v, hvN, hxv⟩
        rw [hxN v hvN] at hxv
        exact Bool.false_ne_true hxv
      · simp [DecTree.eval] at hT
  | branch i lo hi ihLo ihHi =>
      intro P N x hxP hxN hT
      cases hxi : x i
      · have hiP : i ∉ P := fun h => by rw [hxP i h] at hxi; exact Bool.noConfusion hxi
        have hlo : lo.eval x = false := by simpa [DecTree.eval, hxi] using hT
        obtain ⟨S, hS, hSx⟩ := ihLo P (insert i N) x hxP
          (fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvN
            · exact hxi
            · exact hxN v hvN) hlo
        refine ⟨S, ?_, hSx⟩
        simp [DecTree.negClauses, hiP, hS]
      · have hiN : i ∉ N := fun h => by rw [hxN i h] at hxi; exact Bool.noConfusion hxi
        have hhi : hi.eval x = false := by simpa [DecTree.eval, hxi] using hT
        obtain ⟨S, hS, hSx⟩ := ihHi (insert i P) N x
          (fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvP
            · exact hxi
            · exact hxP v hvP) hxN hhi
        refine ⟨S, ?_, hSx⟩
        simp [DecTree.negClauses, hiN, hS]

/-- **Monotone Decision Tree to Width-`≤ d` Monotone DNF:**
Every monotone Boolean function computed by a decision tree of depth `≤ d` is computed by a
monotone DNF whose every term has width at most `d`. -/
theorem monotone_of_decTree_to_monDNF {n : ℕ} (T : DecTree n)
    (f : (Fin n → Bool) → Bool) (hf : MonotoneFn f) (hcomp : ∀ x, T.eval x = f x) :
    ∃ D : MonDNF n, (∀ S ∈ D, S.card ≤ T.depth) ∧ ∀ x, evalDNF D x = f x := by
  refine ⟨T.posTerms ∅ ∅, fun S hS => by simpa using posTerms_card_le T ∅ ∅ S hS, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [evalDNF_eq_true_iff]
  constructor
  · rintro ⟨S, hS, hSx⟩
    exact posTerms_sound T f hf ∅ ∅ (Finset.disjoint_empty_left _)
      (fun y _ _ => hcomp y) S hS x hSx
  · intro hfx
    exact posTerms_complete T ∅ ∅ x (fun _ h => nomatch h) (fun _ h => nomatch h)
      (by rw [hcomp x, hfx])

/-- **Monotone Decision Tree to Width-`≤ d` Monotone CNF:**
Every monotone Boolean function computed by a decision tree of depth `≤ d` is computed by a
monotone CNF whose every clause has width at most `d`. -/
theorem monotone_of_decTree_to_monCNF {n : ℕ} (T : DecTree n)
    (f : (Fin n → Bool) → Bool) (hf : MonotoneFn f) (hcomp : ∀ x, T.eval x = f x) :
    ∃ C : MonCNF n, (∀ S ∈ C, S.card ≤ T.depth) ∧ ∀ x, evalCNF C x = f x := by
  refine ⟨T.negClauses ∅ ∅, fun S hS => by simpa using negClauses_card_le T ∅ ∅ S hS, fun x => ?_⟩
  cases hfx : f x
  · obtain ⟨S, hS, hSx⟩ := negClauses_complete T ∅ ∅ x (fun _ h => nomatch h)
      (fun _ h => nomatch h) (by rw [hcomp x, hfx])
    cases hval : evalCNF (T.negClauses ∅ ∅) x
    · rfl
    · have htrue := (evalCNF_eq_true_iff _ _).mp hval S hS
      rw [htrue] at hSx
      exact absurd hSx Bool.false_ne_true.symm
  · rw [evalCNF_eq_true_iff]
    intro S hS
    cases hSx : orClause S x
    · have hfalse := negClauses_sound T f hf ∅ ∅ (Finset.disjoint_empty_left _)
        (fun y _ _ => hcomp y) S hS x hSx
      rw [hfx] at hfalse
      exact absurd hfalse Bool.false_ne_true.symm
    · rfl


/-! ## Section 6: Width-Bounded `Mon2DAG`, Duality, and Restriction Primitives -/


/-- A gate in a width-`t` monotone DAG (`Mon2DAG`). When `isOr = true`, `base` is a monotone DNF
combined by `OR` with earlier gates in `wires`; when `isOr = false`, `base` is a monotone CNF
combined by `AND` with earlier gates in `wires`. -/
structure Mon2Gate (n : ℕ) where
  -- Polarity: `true` for `OR` (DNF base), `false` for `AND` (CNF base).
  isOr : Bool
  -- Direct width-`≤ t` terms (`isOr = true`) or clauses (`isOr = false`).
  base : List (Finset (Fin n))
  -- Indices of earlier gates (`< idx`) feeding into this gate.
  wires : List ℕ

/-- A monotone DAG circuit above width-`≤ t` bottom terms and clauses. -/
structure Mon2DAG (n : ℕ) where
  -- Topologically ordered list of gates.
  gates : List (Mon2Gate n)
  -- Index of the output gate.
  output : ℕ

/-- Well-formedness of a `Mon2DAG`: every wire points to a strictly earlier gate and
`output` is in range when `gates` is nonempty. -/
def Mon2DAG.WellFormed {n : ℕ} (C : Mon2DAG n) : Prop :=
  (∀ i (hi : i < C.gates.length), ∀ j ∈ (C.gates[i]'hi).wires, j < i) ∧
  (C.gates.length = 0 ∨ C.output < C.gates.length)

/-- Every base term/clause in `C` has cardinality at most `t`. -/
def Mon2DAG.WidthLe {n : ℕ} (C : Mon2DAG n) (t : ℕ) : Prop :=
  ∀ g ∈ C.gates, ∀ S ∈ g.base, S.card ≤ t

/-- Evaluate one `Mon2Gate` given the list `prev` of earlier gate values. -/
def Mon2Gate.evalStep {n : ℕ} (g : Mon2Gate n) (x : Fin n → Bool) (prev : List Bool) : Bool :=
  if g.isOr then
    evalDNF g.base x || g.wires.any (fun j => prev.getD j false)
  else
    evalCNF g.base x && g.wires.all (fun j => prev.getD j true)

/-- Sequential evaluation of all gates in a `Mon2DAG`. -/
def Mon2DAG.evalAll {n : ℕ} (gs : List (Mon2Gate n)) (x : Fin n → Bool) : List Bool :=
  gs.foldl (fun prev g => prev ++ [g.evalStep x prev]) []

/-- Output evaluation of a `Mon2DAG` on input `x : Fin n → Bool`. -/
def Mon2DAG.eval {n : ℕ} (C : Mon2DAG n) (x : Fin n → Bool) : Bool :=
  (Mon2DAG.evalAll C.gates x).getD C.output false

/-- Depth of one `Mon2Gate` given the list `ds` of earlier gate depths (`1` when `wires = []`). -/
def Mon2Gate.depthStep {n : ℕ} (g : Mon2Gate n) (ds : List ℕ) : ℕ :=
  1 + g.wires.foldl (fun acc j => max acc (ds.getD j 0)) 0

/-- Depths of all gates in a `Mon2DAG`. -/
def Mon2DAG.depths {n : ℕ} (gs : List (Mon2Gate n)) : List ℕ :=
  gs.foldl (fun ds g => ds ++ [g.depthStep ds]) []

/-- Maximum gate depth of a `Mon2DAG`. -/
def Mon2DAG.depth {n : ℕ} (C : Mon2DAG n) : ℕ :=
  (Mon2DAG.depths C.gates).foldl max 0

private theorem bop_foldl_max_ge_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a rest ih =>
      simp only [List.foldl_cons]
      exact le_trans (le_max_left init a) (ih (max init a))

private theorem bop_foldl_max_ge_mem (l : List ℕ) (init : ℕ) {a : ℕ} (ha : a ∈ l) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at ha
  | cons x rest ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact le_trans (le_max_right init a) (bop_foldl_max_ge_init rest (max init a))
      · exact ih (max init x) hmem

/-- Upper bound on `List.foldl max` when every element and the initial value are bounded by `M`. -/
theorem bop_foldl_max_le_of_forall (l : List ℕ) (init M : ℕ)
    (hinit : init ≤ M) (hall : ∀ a ∈ l, a ≤ M) : l.foldl max init ≤ M := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
      simp only [List.foldl_cons]
      exact ih (max init x) (max_le hinit (hall x (List.mem_cons_self ..)))
        (fun a ha => hall a (List.mem_cons_of_mem x ha))

private theorem list_all_congr_eq {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.all_cons, h a (List.mem_cons_self ..),
        ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private theorem list_any_congr_eq {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.any_cons, h a (List.mem_cons_self ..),
        ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private theorem foldl_max_map_ge (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc j => max acc (f j)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x rest ih =>
      simp only [List.foldl_cons]
      exact le_trans (le_max_left init (f x)) (ih (max init (f x)))

/-- A `List.foldl` maximum over mapped elements is at least the value at any member. -/
theorem foldl_max_map_ge_mem (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) {j : ℕ} (hj : j ∈ l) :
    f j ≤ l.foldl (fun acc k => max acc (f k)) init := by
  induction l generalizing init with
  | nil => simp at hj
  | cons x rest ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact le_trans (le_max_right init (f j)) (foldl_max_map_ge rest f (max init (f j)))
      · exact ih (max init (f x)) hmem

/-- Upper bound on a `List.foldl` maximum over mapped elements. -/
theorem foldl_max_map_le (l : List ℕ) (f : ℕ → ℕ) (init M : ℕ)
    (hinit : init ≤ M) (hall : ∀ j ∈ l, f j ≤ M) :
    l.foldl (fun acc k => max acc (f k)) init ≤ M := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
      simp only [List.foldl_cons]
      exact ih (max init (f x)) (max_le hinit (hall x (List.mem_cons_self ..)))
        (fun j hj => hall j (List.mem_cons_of_mem x hj))

/-- Length of the accumulator produced by appending one step result per list element. -/
theorem foldl_append_length {α β : Type*} (step : List β → α → β) (gs : List α)
    (acc : List β) :
    (gs.foldl (fun prev g => prev ++ [step prev g]) acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g rest ih =>
      simp only [List.foldl_cons, List.length_cons, ih, List.length_append, List.length_nil]
      omega

private theorem foldl_append_prefix {α β : Type*} (step : List β → α → β) (gs : List α)
    (acc : List β) (j : ℕ) (hj : j < acc.length) :
    (gs.foldl (fun prev g => prev ++ [step prev g]) acc)[j]'(by
      rw [foldl_append_length]; omega) = acc[j]'hj := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
      simp only [List.foldl_cons]
      have hj' : j < (acc ++ [step acc g]).length := by simp; omega
      rw [ih (acc ++ [step acc g]) hj', List.getElem_append_left hj]

private theorem foldl_append_take {α β : Type*} (step : List β → α → β) (gs : List α)
    (acc : List β) (k : ℕ) (hk : k ≤ gs.length) :
    (gs.foldl (fun prev g => prev ++ [step prev g]) acc).take (acc.length + k) =
      (gs.take k).foldl (fun prev g => prev ++ [step prev g]) acc := by
  induction gs generalizing acc k with
  | nil =>
      simp only [List.length_nil, Nat.le_zero] at hk
      subst hk
      simp
  | cons g rest ih =>
      cases k with
      | zero =>
          apply List.ext_getElem
          · simp only [List.length_take, foldl_append_length, List.take_zero, List.foldl_nil]
            omega
          · intro j h1 h2
            rw [List.getElem_take]
            exact foldl_append_prefix step (g :: rest) acc j h2
      | succ k =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hk
          simp only [List.foldl_cons, List.take_succ_cons]
          have hlen : (acc ++ [step acc g]).length + k = acc.length + (k + 1) := by simp; omega
          rw [← hlen]
          exact ih (acc ++ [step acc g]) k hk

private theorem foldl_append_getElem {α β : Type*} (step : List β → α → β) (gs : List α)
    (i : ℕ) (hi : i < gs.length) :
    (gs.foldl (fun prev g => prev ++ [step prev g]) [])[i]'(by
      rw [foldl_append_length]; simp; omega) =
      step ((gs.foldl (fun prev g => prev ++ [step prev g]) []).take i) (gs[i]'hi) := by
  have htake : gs.take (i + 1) = gs.take i ++ [gs[i]'hi] := List.take_succ_eq_append_getElem hi
  have h1 := foldl_append_take step gs [] (i + 1) hi
  simp only [List.length_nil, Nat.zero_add] at h1
  have h2 := foldl_append_take step gs [] i (le_of_lt hi)
  simp only [List.length_nil, Nat.zero_add] at h2
  have hlenI : ((gs.take i).foldl (fun prev g => prev ++ [step prev g]) []).length = i := by
    rw [foldl_append_length, List.length_take]; simp; omega
  have hgetQ : (gs.foldl (fun prev g => prev ++ [step prev g]) [])[i]? =
      some (step ((gs.foldl (fun prev g => prev ++ [step prev g]) []).take i) (gs[i]'hi)) := by
    have hlt1 : i < ((gs.foldl (fun prev g => prev ++ [step prev g]) []).take (i + 1)).length := by
      rw [List.length_take, foldl_append_length]; simp; omega
    have hlt2 : i < (gs.foldl (fun prev g => prev ++ [step prev g]) []).length := by
      rw [foldl_append_length]; simp; omega
    calc (gs.foldl (fun prev g => prev ++ [step prev g]) [])[i]?
        = ((gs.foldl (fun prev g => prev ++ [step prev g]) []).take (i + 1))[i]? := by
            rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, List.getElem_take]
      _ = ((gs.take (i + 1)).foldl (fun prev g => prev ++ [step prev g]) [])[i]? := by rw [h1]
      _ = (((gs.take i).foldl (fun prev g => prev ++ [step prev g]) []) ++
            [step ((gs.take i).foldl (fun prev g => prev ++ [step prev g]) []) (gs[i]'hi)])[i]? := by
            rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      _ = some (step ((gs.take i).foldl (fun prev g => prev ++ [step prev g]) []) (gs[i]'hi)) := by
            rw [List.getElem?_append_right (Nat.le_of_eq hlenI), hlenI, Nat.sub_self]
            rfl
      _ = some (step ((gs.foldl (fun prev g => prev ++ [step prev g]) []).take i) (gs[i]'hi)) := by
            rw [← h2]
  have hlt : i < (gs.foldl (fun prev g => prev ++ [step prev g]) []).length := by
    rw [foldl_append_length]; simp; omega
  rw [List.getElem?_eq_getElem hlt] at hgetQ
  exact Option.some.inj hgetQ

private theorem list_getD_take_of_lt {α : Type*} (l : List α) (i j : ℕ) (d : α) (hji : j < i) :
    (l.take i).getD j d = l.getD j d := by
  by_cases hj : j < l.length
  · have hj' : j < (l.take i).length := by rw [List.length_take]; omega
    simp only [List.getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
      Option.getD_some, List.getElem_take]
  · have hj' : ¬ j < (l.take i).length := by rw [List.length_take]; omega
    simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
      List.getElem?_eq_none (Nat.le_of_not_lt hj'), Option.getD_none]

/-- Gate-by-gate evaluation characterization for a well-formed `Mon2DAG`. -/
theorem mon2DAG_evalAll_getElem {n : ℕ} (C : Mon2DAG n) (hwf : C.WellFormed)
    (x : Fin n → Bool) (i : ℕ) (hi : i < C.gates.length) :
    (Mon2DAG.evalAll C.gates x)[i]'(by
      unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega) =
      (C.gates[i]'hi).evalStep x (Mon2DAG.evalAll C.gates x) := by
  unfold Mon2DAG.evalAll
  rw [foldl_append_getElem (fun prev g => g.evalStep x prev) C.gates i hi]
  unfold Mon2Gate.evalStep
  cases (C.gates[i]'hi).isOr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact list_all_congr_eq _ (fun j hj => list_getD_take_of_lt _ i j true (hwf.1 i hi j hj))
  · simp only [↓reduceIte]
    congr 1
    exact list_any_congr_eq _ (fun j hj => list_getD_take_of_lt _ i j false (hwf.1 i hi j hj))

/-- Gate-by-gate depth characterization for a well-formed `Mon2DAG`. -/
theorem mon2DAG_depths_getElem {n : ℕ} (C : Mon2DAG n) (hwf : C.WellFormed)
    (i : ℕ) (hi : i < C.gates.length) :
    (Mon2DAG.depths C.gates)[i]'(by
      unfold Mon2DAG.depths; rw [foldl_append_length]; simp; omega) =
      (C.gates[i]'hi).depthStep (Mon2DAG.depths C.gates) := by
  unfold Mon2DAG.depths
  rw [foldl_append_getElem (fun ds g => g.depthStep ds) C.gates i hi]
  unfold Mon2Gate.depthStep
  congr 1
  have hcongr : ∀ (ws : List ℕ) (init : ℕ), (∀ j ∈ ws, j < i) →
      ws.foldl (fun acc j => max acc ((Mon2DAG.depths C.gates |>.take i).getD j 0)) init =
      ws.foldl (fun acc j => max acc ((Mon2DAG.depths C.gates).getD j 0)) init := by
    intro ws
    induction ws with
    | nil => intro _ _; rfl
    | cons j rest ih =>
        intro init hall
        simp only [List.foldl_cons]
        rw [list_getD_take_of_lt _ i j 0 (hall j (List.mem_cons_self ..))]
        exact ih _ (fun k hk => hall k (List.mem_cons_of_mem j hk))
  exact hcongr (C.gates[i]'hi).wires 0 (hwf.1 i hi)

/-- Gate-by-gate evaluation characterization for a well-formed `MonDAG`. -/
theorem monDAG_evalAll_getElem {n : ℕ} (C : MonDAG n) (hwf : C.WellFormed)
    (x : Fin n → Bool) (i : ℕ) (hi : i < C.gates.length) :
    (MonDAG.evalAll C.gates x)[i]'(by
      unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega) =
      (C.gates[i]'hi).evalStep x (MonDAG.evalAll C.gates x) := by
  unfold MonDAG.evalAll
  rw [foldl_append_getElem (fun prev g => g.evalStep x prev) C.gates i hi]
  unfold MonDAGGate.evalStep
  cases (C.gates[i]'hi).isOr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact list_all_congr_eq _ (fun j hj => list_getD_take_of_lt _ i j true (hwf.1 i hi j hj))
  · simp only [↓reduceIte]
    congr 1
    exact list_any_congr_eq _ (fun j hj => list_getD_take_of_lt _ i j false (hwf.1 i hi j hj))

/-- Gate-by-gate depth characterization for a well-formed `MonDAG`. -/
theorem monDAG_depths_getElem {n : ℕ} (C : MonDAG n) (hwf : C.WellFormed)
    (i : ℕ) (hi : i < C.gates.length) :
    (MonDAG.depths C.gates)[i]'(by
      unfold MonDAG.depths; rw [foldl_append_length]; simp; omega) =
      (C.gates[i]'hi).depthStep (MonDAG.depths C.gates) := by
  unfold MonDAG.depths
  rw [foldl_append_getElem (fun ds g => g.depthStep ds) C.gates i hi]
  unfold MonDAGGate.depthStep
  congr 1
  have hcongr : ∀ (ws : List ℕ) (init : ℕ), (∀ j ∈ ws, j < i) →
      ws.foldl (fun acc j => max acc ((MonDAG.depths C.gates |>.take i).getD j 0)) init =
      ws.foldl (fun acc j => max acc ((MonDAG.depths C.gates).getD j 0)) init := by
    intro ws
    induction ws with
    | nil => intro _ _; rfl
    | cons j rest ih =>
        intro init hall
        simp only [List.foldl_cons]
        rw [list_getD_take_of_lt _ i j 0 (hall j (List.mem_cons_self ..))]
        exact ih _ (fun k hk => hall k (List.mem_cons_of_mem j hk))
  exact hcongr (C.gates[i]'hi).wires 0 (hwf.1 i hi)

/-- Every gate in a well-formed `Mon2DAG` has positive depth. -/
theorem mon2DAG_depths_pos {n : ℕ} (C : Mon2DAG n) (hwf : C.WellFormed)
    (i : ℕ) (hi : i < C.gates.length) :
    1 ≤ (Mon2DAG.depths C.gates).getD i 0 := by
  have hlen : (Mon2DAG.depths C.gates).length = C.gates.length := by
    unfold Mon2DAG.depths; rw [foldl_append_length]; simp
  have hi' : i < (Mon2DAG.depths C.gates).length := hlen ▸ hi
  simp only [List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
  rw [mon2DAG_depths_getElem C hwf i hi]
  unfold Mon2Gate.depthStep
  omega

/-- Every gate in a well-formed `MonDAG` has positive depth. -/
theorem monDAG_depths_pos {n : ℕ} (C : MonDAG n) (hwf : C.WellFormed)
    (i : ℕ) (hi : i < C.gates.length) :
    1 ≤ (MonDAG.depths C.gates).getD i 0 := by
  have hlen : (MonDAG.depths C.gates).length = C.gates.length := by
    unfold MonDAG.depths; rw [foldl_append_length]; simp
  have hi' : i < (MonDAG.depths C.gates).length := hlen ▸ hi
  simp only [List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
  rw [monDAG_depths_getElem C hwf i hi]
  unfold MonDAGGate.depthStep
  omega

/-- Each gate's depth in a `Mon2DAG` is bounded by the overall circuit depth. -/
theorem mon2DAG_depth_getD_le {n : ℕ} (C : Mon2DAG n) (i : ℕ) (hi : i < C.gates.length) :
    (Mon2DAG.depths C.gates).getD i 0 ≤ C.depth := by
  have hlen : (Mon2DAG.depths C.gates).length = C.gates.length := by
    unfold Mon2DAG.depths; rw [foldl_append_length]; simp
  have hi' : i < (Mon2DAG.depths C.gates).length := hlen ▸ hi
  simp only [List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact bop_foldl_max_ge_mem (Mon2DAG.depths C.gates) 0 (List.getElem_mem hi')

/-- Each gate's depth in a `MonDAG` is bounded by the overall circuit depth. -/
theorem monDAG_depth_getD_le {n : ℕ} (C : MonDAG n) (i : ℕ) (hi : i < C.gates.length) :
    (MonDAG.depths C.gates).getD i 0 ≤ C.depth := by
  have hlen : (MonDAG.depths C.gates).length = C.gates.length := by
    unfold MonDAG.depths; rw [foldl_append_length]; simp
  have hi' : i < (MonDAG.depths C.gates).length := hlen ▸ hi
  simp only [List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact bop_foldl_max_ge_mem (MonDAG.depths C.gates) 0 (List.getElem_mem hi')

/-- Self-duality of odd-variable majority `MAJ_{2K + 1} = Th_{K + 1}^{2K + 1}`:
complementing all inputs complements the output. -/
theorem thK_balanced_self_dual (K : ℕ) (x : Fin (2 * K + 1) → Bool) :
    thK (2 * K + 1) (K + 1) (fun i => !x i) = !thK (2 * K + 1) (K + 1) x := by
  unfold thK hammingWeight
  have hcomp : (Finset.univ.filter fun i : Fin (2 * K + 1) => (!x i) = true) =
      (Finset.univ.filter fun i : Fin (2 * K + 1) => x i = true)ᶜ := by
    ext i
    cases x i <;> simp
  rw [hcomp, Finset.card_compl, Fintype.card_fin]
  by_cases h : K + 1 ≤ (Finset.univ.filter fun i : Fin (2 * K + 1) => x i = true).card
  · have h' : ¬ K + 1 ≤ 2 * K + 1 - (Finset.univ.filter fun i : Fin (2 * K + 1) => x i = true).card := by
      omega
    simp [h, h']
  · have h' : K + 1 ≤ 2 * K + 1 - (Finset.univ.filter fun i : Fin (2 * K + 1) => x i = true).card := by
      omega
    simp [h, h']

/-- De Morgan dual of a `Mon2DAG`: flips `isOr` on every gate while preserving `base`, `wires`,
depth, width, and gate count. -/
def Mon2DAG.dual {n : ℕ} (C : Mon2DAG n) : Mon2DAG n :=
  { gates := C.gates.map fun g => { g with isOr := !g.isOr }
    output := C.output }

/-- Duality preserves well-formedness of a `Mon2DAG`. -/
theorem mon2DAG_dual_wf {n : ℕ} (C : Mon2DAG n) (hwf : C.WellFormed) :
    C.dual.WellFormed := by
  refine ⟨fun i hi j hj => ?_, ?_⟩
  · simp only [Mon2DAG.dual, List.length_map] at hi
    simp only [Mon2DAG.dual, List.getElem_map] at hj
    exact hwf.1 i hi j hj
  · simp only [Mon2DAG.dual, List.length_map]
    exact hwf.2

/-- Duality preserves the bottom-layer width bound of a `Mon2DAG`. -/
theorem mon2DAG_dual_width {n t : ℕ} (C : Mon2DAG n) (hw : C.WidthLe t) :
    C.dual.WidthLe t := by
  intro g hg S hS
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  exact hw g₀ hg₀ S hS

/-- Duality preserves the depth vector of a well-formed `Mon2DAG`. -/
theorem mon2DAG_dual_depths {n : ℕ} (C : Mon2DAG n) (hwf : C.WellFormed) :
    Mon2DAG.depths C.dual.gates = Mon2DAG.depths C.gates := by
  apply List.ext_getElem
  · unfold Mon2DAG.depths
    simp [Mon2DAG.dual, foldl_append_length]
  · intro i h1 h2
    have hi : i < C.gates.length := by
      unfold Mon2DAG.depths at h2; rw [foldl_append_length] at h2; simpa using h2
    have hstrong : ∀ k (hk : k < C.gates.length),
        (Mon2DAG.depths C.dual.gates)[k]'(by
          unfold Mon2DAG.depths; rw [foldl_append_length]; simp [Mon2DAG.dual]; omega) =
        (Mon2DAG.depths C.gates)[k]'(by
          unfold Mon2DAG.depths; rw [foldl_append_length]; simp; omega) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
          intro hk
          have hk' : k < C.dual.gates.length := by simpa [Mon2DAG.dual] using hk
          rw [mon2DAG_depths_getElem C.dual (mon2DAG_dual_wf C hwf) k hk',
            mon2DAG_depths_getElem C hwf k hk]
          unfold Mon2Gate.depthStep
          simp only [Mon2DAG.dual, List.getElem_map]
          congr 1
          have hfl : ∀ (ws : List ℕ) (init : ℕ), (∀ j ∈ ws, j < k) →
              ws.foldl (fun acc j => max acc ((Mon2DAG.depths C.dual.gates).getD j 0)) init =
              ws.foldl (fun acc j => max acc ((Mon2DAG.depths C.gates).getD j 0)) init := by
            intro ws
            induction ws with
            | nil => intro _ _; rfl
            | cons j rest ihr =>
                intro init hall
                simp only [List.foldl_cons]
                have hjk := hall j (List.mem_cons_self ..)
                have hjl : j < C.gates.length := lt_trans hjk hk
                have hjl1 : j < (Mon2DAG.depths C.dual.gates).length := by
                  unfold Mon2DAG.depths; rw [foldl_append_length]; simp [Mon2DAG.dual]; omega
                have hjl2 : j < (Mon2DAG.depths C.gates).length := by
                  unfold Mon2DAG.depths; rw [foldl_append_length]; simp; omega
                have hget : (Mon2DAG.depths C.dual.gates).getD j 0 =
                    (Mon2DAG.depths C.gates).getD j 0 := by
                  simp only [List.getD, List.getElem?_eq_getElem hjl1, List.getElem?_eq_getElem hjl2,
                    Option.getD_some]
                  exact ih j hjk hjl
                rw [hget]
                exact ihr _ (fun m hm => hall m (List.mem_cons_of_mem j hm))
          exact hfl (C.gates[k]'hk).wires 0 (hwf.1 k hk)
    exact hstrong i hi

/-- De Morgan evaluation identity for the dual of a well-formed `Mon2DAG`. -/
theorem mon2DAG_dual_eval {n : ℕ} (C : Mon2DAG n) (hwf : C.WellFormed)
    (hout : C.output < C.gates.length) (x : Fin n → Bool) :
    C.dual.eval x = !C.eval (fun i => !x i) := by
  have hstrong : ∀ k (hk : k < C.gates.length),
      (Mon2DAG.evalAll C.dual.gates x)[k]'(by
        unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp [Mon2DAG.dual]; omega) =
      !(Mon2DAG.evalAll C.gates (fun i => !x i))[k]'(by
        unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hk' : k < C.dual.gates.length := by simpa [Mon2DAG.dual] using hk
        rw [mon2DAG_evalAll_getElem C.dual (mon2DAG_dual_wf C hwf) x k hk',
          mon2DAG_evalAll_getElem C hwf (fun i => !x i) k hk]
        have hgk : C.dual.gates[k]'hk' =
            { (C.gates[k]'hk) with isOr := !(C.gates[k]'hk).isOr } := by
          simp [Mon2DAG.dual]
        rw [hgk]
        unfold Mon2Gate.evalStep
        have hget : ∀ j ∈ (C.gates[k]'hk).wires, ∀ d : Bool,
            (Mon2DAG.evalAll C.dual.gates x).getD j d =
            !(Mon2DAG.evalAll C.gates (fun i => !x i)).getD j (!d) := by
          intro j hj d
          have hjk := hwf.1 k hk j hj
          have hjl : j < C.gates.length := lt_trans hjk hk
          have hjl1 : j < (Mon2DAG.evalAll C.dual.gates x).length := by
            unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp [Mon2DAG.dual]; omega
          have hjl2 : j < (Mon2DAG.evalAll C.gates (fun i => !x i)).length := by
            unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega
          simp only [List.getD, List.getElem?_eq_getElem hjl1, List.getElem?_eq_getElem hjl2,
            Option.getD_some]
          exact ih j hjk hjl
        cases (C.gates[k]'hk).isOr
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, Bool.not_and,
            evalDNF_eq_not_evalCNF_not]
          congr 1
          apply Bool.eq_iff_iff.mpr
          rw [List.any_eq_true, Bool.not_eq_true', List.all_eq_false]
          constructor
          · rintro ⟨j, hj, htrue⟩
            refine ⟨j, hj, ?_⟩
            rw [hget j hj false] at htrue
            simpa using htrue
          · rintro ⟨j, hj, hfalse⟩
            refine ⟨j, hj, ?_⟩
            rw [hget j hj false]
            simpa using hfalse
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_or]
          have hcnf : evalCNF (C.gates[k]'hk).base x = !evalDNF (C.gates[k]'hk).base (fun i => !x i) := by
            rw [evalDNF_eq_not_evalCNF_not, Bool.not_not]
            congr 1; funext i; simp
          rw [hcnf]
          congr 1
          apply Bool.eq_iff_iff.mpr
          rw [List.all_eq_true, Bool.not_eq_true', List.any_eq_false]
          constructor
          · intro hall j hj
            have h1 := hall j hj
            rw [hget j hj true] at h1
            simpa using h1
          · intro hall j hj
            have h1 := hall j hj
            rw [hget j hj true]
            simpa using h1
  unfold Mon2DAG.eval
  have hl1 : C.output < (Mon2DAG.evalAll C.dual.gates x).length := by
    unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp [Mon2DAG.dual]; omega
  have hl2 : C.output < (Mon2DAG.evalAll C.gates (fun i => !x i)).length := by
    unfold Mon2DAG.evalAll; rw [foldl_append_length]; simp; omega
  have houtD : C.dual.output = C.output := rfl
  rw [houtD]
  simp only [List.getD, List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, Option.getD_some]
  exact hstrong C.output hout


/-- Pull back a `Finset (Fin N)` onto `Fin M` along an equivalence `e : Fin M ≃ ρ.stars`. -/
def pullFinset {N M : ℕ} (ρ : MonRestrict N) (e : Fin M ≃ {i : Fin N // i ∈ ρ.stars})
    (S : Finset (Fin N)) : Finset (Fin M) :=
  Finset.univ.filter fun j : Fin M => (e j).1 ∈ S

/-- Pulling a variable set back onto free variables cannot increase its cardinality. -/
theorem pullFinset_card_le {N M : ℕ} (ρ : MonRestrict N)
    (e : Fin M ≃ {i : Fin N // i ∈ ρ.stars}) (S : Finset (Fin N)) :
    (pullFinset ρ e S).card ≤ S.card := by
  apply Finset.card_le_card_of_injOn (fun j : Fin M => (e j).1)
  · intro j hj
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
  · intro j₁ _ j₂ _ heq
    exact e.injective (Subtype.ext heq)

/-- Restrict a DNF or CNF `base` under `ρ` and reindex live variables along `e : Fin M ≃ ρ.stars`. -/
def restrictBase {N M : ℕ} (isOr : Bool) (ρ : MonRestrict N)
    (e : Fin M ≃ {i : Fin N // i ∈ ρ.stars}) (base : List (Finset (Fin N))) :
    List (Finset (Fin M)) :=
  if isOr then
    (base.filter fun S => decide (Disjoint S ρ.zeroVars)).map (pullFinset ρ e)
  else
    (base.filter fun S => decide (Disjoint S ρ.oneVars)).map (pullFinset ρ e)

/-- Restricting a base list of terms or clauses preserves any width upper bound `t`. -/
theorem restrictBase_width {N M t : ℕ} (isOr : Bool) (ρ : MonRestrict N)
    (e : Fin M ≃ {i : Fin N // i ∈ ρ.stars}) (base : List (Finset (Fin N)))
    (hw : ∀ S ∈ base, S.card ≤ t) :
    ∀ S' ∈ restrictBase isOr ρ e base, S'.card ≤ t := by
  intro S' hS'
  unfold restrictBase at hS'
  split_ifs at hS'
  · rcases List.mem_map.mp hS' with ⟨S, hSf, rfl⟩
    exact le_trans (pullFinset_card_le ρ e S) (hw S (List.mem_filter.mp hSf).1)
  · rcases List.mem_map.mp hS' with ⟨S, hSf, rfl⟩
    exact le_trans (pullFinset_card_le ρ e S) (hw S (List.mem_filter.mp hSf).1)

/-- Evaluating a restricted monotone DNF base agrees with evaluating on the embedded input. -/
theorem evalDNF_restrictBase {N M : ℕ} (ρ : MonRestrict N)
    (e : Fin M ≃ {i : Fin N // i ∈ ρ.stars}) (base : List (Finset (Fin N))) (y : Fin M → Bool) :
    evalDNF (restrictBase true ρ e base) y = evalDNF base (ρ.embed e y) := by
  apply Bool.eq_iff_iff.mpr
  rw [evalDNF_eq_true_iff, evalDNF_eq_true_iff]
  simp only [restrictBase, ↓reduceIte]
  constructor
  · rintro ⟨T', hT', hT'y⟩
    rcases List.mem_map.mp hT' with ⟨T, hTf, rfl⟩
    have hTB : T ∈ base := (List.mem_filter.mp hTf).1
    have hdisj : Disjoint T ρ.zeroVars := of_decide_eq_true (List.mem_filter.mp hTf).2
    refine ⟨T, hTB, decide_eq_true (fun i hiT => ?_)⟩
    unfold MonRestrict.embed
    split
    · next b hρ =>
        cases b
        · exfalso
          exact Finset.disjoint_left.mp hdisj hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩)
        · rfl
    · next hρ =>
        have hmem : e.symm ⟨i, by simp [MonRestrict.stars, hρ]⟩ ∈ pullFinset ρ e T := by
          unfold pullFinset
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa using hiT
        unfold andTerm at hT'y
        exact of_decide_eq_true hT'y _ hmem
  · rintro ⟨T, hTB, hTy⟩
    unfold andTerm at hTy
    have hTy' := of_decide_eq_true hTy
    have hdisj : Disjoint T ρ.zeroVars := by
      rw [Finset.disjoint_left]
      intro i hiT hiZ
      have h0 : ρ i = some false := (Finset.mem_filter.mp hiZ).2
      have h1 := hTy' i hiT
      unfold MonRestrict.embed at h1
      split at h1
      · next b hρ => rw [h0] at hρ; injection hρ with hb; subst hb; exact Bool.noConfusion h1
      · next hρ => rw [h0] at hρ; cases hρ
    refine ⟨pullFinset ρ e T,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hTB, decide_eq_true hdisj⟩),
      decide_eq_true (fun j hj => ?_)⟩
    have hiT : (e j).1 ∈ T := (Finset.mem_filter.mp hj).2
    have h1 := hTy' (e j).1 hiT
    have hstar : ρ (e j).1 = none := (Finset.mem_filter.mp (e j).2).2
    unfold MonRestrict.embed at h1
    split at h1
    · next b hρ => rw [hstar] at hρ; simp at hρ
    · next hρ =>
        have hsub : (⟨(e j).1, by simp [MonRestrict.stars]⟩ : {i // i ∈ ρ.stars}) = e j := by
          ext; rfl
        simpa [hsub] using h1

/-- Evaluating a restricted monotone CNF base agrees with evaluating on the embedded input. -/
theorem evalCNF_restrictBase {N M : ℕ} (ρ : MonRestrict N)
    (e : Fin M ≃ {i : Fin N // i ∈ ρ.stars}) (base : List (Finset (Fin N))) (y : Fin M → Bool) :
    evalCNF (restrictBase false ρ e base) y = evalCNF base (ρ.embed e y) := by
  apply Bool.eq_iff_iff.mpr
  rw [evalCNF_eq_true_iff, evalCNF_eq_true_iff]
  simp only [restrictBase, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h C hCB
    by_cases hdisj : Disjoint C ρ.oneVars
    · have hCmem : pullFinset ρ e C ∈ (base.filter fun S => decide (Disjoint S ρ.oneVars)).map
          (pullFinset ρ e) :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hCB, decide_eq_true hdisj⟩)
      have hor := h (pullFinset ρ e C) hCmem
      unfold orClause at hor ⊢
      obtain ⟨j, hj, hyj⟩ := of_decide_eq_true hor
      have hiC : (e j).1 ∈ C := (Finset.mem_filter.mp hj).2
      have hstar : ρ (e j).1 = none := (Finset.mem_filter.mp (e j).2).2
      refine decide_eq_true ⟨(e j).1, hiC, ?_⟩
      unfold MonRestrict.embed
      split
      · next b hρ => rw [hstar] at hρ; simp at hρ
      · next hρ =>
          have hsub : (⟨(e j).1, by simp [MonRestrict.stars]⟩ : {i // i ∈ ρ.stars}) = e j := by
            ext; rfl
          simpa [hsub] using hyj
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨i, hiC, hiO⟩
      have h1 : ρ i = some true := (Finset.mem_filter.mp hiO).2
      unfold orClause
      refine decide_eq_true ⟨i, hiC, ?_⟩
      unfold MonRestrict.embed
      split
      · next b hρ => rw [h1] at hρ; exact Option.some.inj hρ.symm
      · next hρ => rw [h1] at hρ; cases hρ
  · intro h C' hC'
    rcases List.mem_map.mp hC' with ⟨C, hCf, rfl⟩
    have hCB : C ∈ base := (List.mem_filter.mp hCf).1
    have hdisj : Disjoint C ρ.oneVars := of_decide_eq_true (List.mem_filter.mp hCf).2
    have hor := h C hCB
    unfold orClause at hor ⊢
    obtain ⟨i, hiC, hxi⟩ := of_decide_eq_true hor
    unfold MonRestrict.embed at hxi
    split at hxi
    · next b hρ =>
        cases b
        · simp at hxi
        · exfalso
          exact Finset.disjoint_left.mp hdisj hiC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩)
    · next hρ =>
        refine decide_eq_true ⟨e.symm ⟨i, by simp [MonRestrict.stars, hρ]⟩, ?_, hxi⟩
        unfold pullFinset
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa using hiC

/-- Counting union bound guaranteeing a restriction in `ResSpace` avoiding all bad events. -/
theorem exists_resSpace_avoid_bad {N M a b : ℕ} (hsum : M + a + b = N)
    {ι : Type*} (I : Finset ι) (bad : ι → Finset (MonRestrict N)) (p q : ℕ)
    (_hp : 0 < p) (hunion : I.card * q < p)
    (hper : ∀ i ∈ I, p * ((ResSpace N M a b).filter fun ρ => ρ ∈ bad i).card ≤
      q * (ResSpace N M a b).card) :
    ∃ ρ ∈ ResSpace N M a b, ∀ i ∈ I, ρ ∉ bad i := by
  have hne : 0 < (ResSpace N M a b).card := by
    rw [card_resSpace hsum]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  let allBad := I.biUnion fun i => (ResSpace N M a b).filter fun ρ => ρ ∈ bad i
  have hlt : allBad.card < (ResSpace N M a b).card := by
    have hmul : p * allBad.card < p * (ResSpace N M a b).card := by
      calc p * allBad.card
          ≤ p * ∑ i ∈ I, ((ResSpace N M a b).filter fun ρ => ρ ∈ bad i).card :=
            Nat.mul_le_mul_left p Finset.card_biUnion_le
        _ = ∑ i ∈ I, p * ((ResSpace N M a b).filter fun ρ => ρ ∈ bad i).card :=
            Finset.mul_sum ..
        _ ≤ ∑ _i ∈ I, q * (ResSpace N M a b).card := Finset.sum_le_sum hper
        _ = (I.card * q) * (ResSpace N M a b).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
        _ < p * (ResSpace N M a b).card := Nat.mul_lt_mul_of_pos_right hunion hne
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdiff : ((ResSpace N M a b) \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : ResSpace N M a b ⊆ allBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨ρ, hρ⟩ := hdiff
  rw [Finset.mem_sdiff] at hρ
  refine ⟨ρ, hρ.1, fun i hi hbad => hρ.2 ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hρ.1, hbad⟩⟩

/-- Pull back a decision tree on `Fin N` through a restriction `ρ` and star bijection
`e : Fin M ≃ ρ.stars`, eliminating branches on fixed variables. -/
def pullDecTree {N M : ℕ} (ρ : MonRestrict N) (e : Fin M ≃ {i : Fin N // i ∈ ρ.stars}) :
    DecTree N → DecTree M
  | .leaf b => .leaf b
  | .branch v lo hi =>
      match hv : ρ v with
      | some false => pullDecTree ρ e lo
      | some true => pullDecTree ρ e hi
      | none =>
          .branch (e.symm ⟨v, by simp [MonRestrict.stars, hv]⟩)
            (pullDecTree ρ e lo) (pullDecTree ρ e hi)

/-- Pulling a decision tree back along a restriction cannot increase its depth. -/
theorem pullDecTree_depth_le {N M : ℕ} (ρ : MonRestrict N)
    (e : Fin M ≃ {i : Fin N // i ∈ ρ.stars}) (T : DecTree N) :
    (pullDecTree ρ e T).depth ≤ T.depth := by
  induction T with
  | leaf _ => exact le_rfl
  | branch v lo hi ihLo ihHi =>
      simp only [pullDecTree, DecTree.depth]
      split
      · exact le_trans ihLo (by omega)
      · exact le_trans ihHi (by omega)
      · simp only [DecTree.depth]; omega

/-- Evaluating a pulled-back decision tree agrees with evaluating on the embedded input. -/
theorem pullDecTree_eval {N M : ℕ} (ρ : MonRestrict N)
    (e : Fin M ≃ {i : Fin N // i ∈ ρ.stars}) (T : DecTree N) (y : Fin M → Bool) :
    (pullDecTree ρ e T).eval y = T.eval (ρ.embed e y) := by
  induction T with
  | leaf _ => rfl
  | branch v lo hi ihLo ihHi =>
      simp only [pullDecTree, DecTree.eval]
      split
      · next hv =>
          have hval : ρ.embed e y v = false := by
            unfold MonRestrict.embed
            split
            · next b hρ => rw [hv] at hρ; exact (Option.some.inj hρ).symm
            · next hρ => rw [hv] at hρ; cases hρ
          simp [hval, ihLo]
      · next hv =>
          have hval : ρ.embed e y v = true := by
            unfold MonRestrict.embed
            split
            · next b hρ => rw [hv] at hρ; exact (Option.some.inj hρ).symm
            · next hρ => rw [hv] at hρ; cases hρ
          simp [hval, ihHi]
      · next hv =>
          have hval : ρ.embed e y v = y (e.symm ⟨v, by simp [MonRestrict.stars, hv]⟩) := by
            unfold MonRestrict.embed
            split
            · next b hρ => rw [hv] at hρ; cases hρ
            · next hρ => rfl
          simp only [DecTree.eval, hval]
          split_ifs <;> assumption

/-- Applying `ρ` to an input already embedded via `ρ.embed` leaves the input unchanged. -/
theorem restrict_apply_embed {N M : ℕ} (ρ : MonRestrict N)
    (e : Fin M ≃ {i : Fin N // i ∈ ρ.stars}) (y : Fin M → Bool) :
    ρ.apply (ρ.embed e y) = ρ.embed e y := by
  funext v
  unfold MonRestrict.apply MonRestrict.embed
  split
  · next b hρ => simp [hρ]
  · next hρ => simp [hρ]


/-- Restrict a `MonDAG n` to its first `m ≤ n` variables by fixing variables `i ≥ m` to `0`. -/
def MonDAG.restrictZeroPad {n m : ℕ} (_hmn : m ≤ n) (C : MonDAG n) : MonDAG m :=
  let keepVars (vs : List (Fin n)) : List (Fin m) :=
    vs.filterMap fun i => if h : i.1 < m then some ⟨i.1, h⟩ else none
  let mapGate (g : MonDAGGate n) : MonDAGGate m :=
    if g.isOr then
      { isOr := true, vars := keepVars g.vars, wires := g.wires }
    else
      if g.vars.any (fun i => decide (m ≤ i.1)) then
        -- An AND gate reading a `0`-fixed variable is identically `false`, represented as empty OR!
        { isOr := true, vars := [], wires := [] }
      else
        { isOr := false, vars := keepVars g.vars, wires := g.wires }
  { gates := C.gates.map mapGate, output := C.output }

/-- Zero-padding restriction preserves well-formedness of a `MonDAG`. -/
theorem monDAG_restrictZeroPad_wf {n m : ℕ} (hmn : m ≤ n) (C : MonDAG n)
    (hwf : C.WellFormed) : (C.restrictZeroPad hmn).WellFormed := by
  refine ⟨fun i hi j hj => ?_, ?_⟩
  · simp only [MonDAG.restrictZeroPad, List.length_map] at hi
    simp only [MonDAG.restrictZeroPad, List.getElem_map] at hj
    split_ifs at hj
    · exact hwf.1 i hi j hj
    · simp at hj
    · exact hwf.1 i hi j hj
  · simp only [MonDAG.restrictZeroPad, List.length_map]; exact hwf.2

/-- Zero-padding restriction does not increase the depth of a well-formed `MonDAG`. -/
theorem monDAG_restrictZeroPad_depth {n m : ℕ} (hmn : m ≤ n) (C : MonDAG n)
    (hwf : C.WellFormed) : (C.restrictZeroPad hmn).depth ≤ C.depth := by
  have hle : ∀ i (hi : i < C.gates.length),
      (MonDAG.depths (C.restrictZeroPad hmn).gates).getD i 0 ≤ (MonDAG.depths C.gates).getD i 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        intro hi
        have hi' : i < (C.restrictZeroPad hmn).gates.length := by
          simpa [MonDAG.restrictZeroPad] using hi
        have hl1 : i < (MonDAG.depths (C.restrictZeroPad hmn).gates).length := by
          unfold MonDAG.depths; rw [foldl_append_length]; simp [MonDAG.restrictZeroPad]; omega
        have hl2 : i < (MonDAG.depths C.gates).length := by
          unfold MonDAG.depths; rw [foldl_append_length]; simp; omega
        simp only [List.getD, List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
          Option.getD_some]
        rw [monDAG_depths_getElem (C.restrictZeroPad hmn) (monDAG_restrictZeroPad_wf hmn C hwf) i hi',
          monDAG_depths_getElem C hwf i hi]
        unfold MonDAGGate.depthStep
        simp only [MonDAG.restrictZeroPad, List.getElem_map]
        have hws_sub : ∀ ws : List ℕ, (∀ j ∈ ws, j ∈ (C.gates[i]'hi).wires) →
            ws.foldl (fun acc j => max acc ((MonDAG.depths (C.restrictZeroPad hmn).gates).getD j 0)) 0 ≤
            (C.gates[i]'hi).wires.foldl (fun acc j => max acc ((MonDAG.depths C.gates).getD j 0)) 0 := by
          intro ws hsub
          apply foldl_max_map_le _ _ 0 _ (Nat.zero_le _)
          intro j hj
          have hjW := hsub j hj
          have hji := hwf.1 i hi j hjW
          exact le_trans (ih j hji (lt_trans hji hi))
            (foldl_max_map_ge_mem (C.gates[i]'hi).wires
              (fun k => (MonDAG.depths C.gates).getD k 0) 0 hjW)
        split_ifs
        · exact Nat.add_le_add_left (hws_sub _ fun _ h => h) 1
        · simp
        · exact Nat.add_le_add_left (hws_sub _ fun _ h => h) 1
  unfold MonDAG.depth
  apply bop_foldl_max_le_of_forall _ 0 C.depth (Nat.zero_le _)
  intro d hdmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdmem
  have hiLen : i < C.gates.length := by
    unfold MonDAG.depths at hi; rw [foldl_append_length] at hi
    simp [MonDAG.restrictZeroPad] at hi; exact hi
  have h1 := hle i hiLen
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1
  exact le_trans h1 (monDAG_depth_getD_le C i hiLen)

/-- Evaluating a zero-padded `MonDAG` agrees with zero-padding the input vector. -/
theorem monDAG_restrictZeroPad_eval {n m : ℕ} (hmn : m ≤ n) (C : MonDAG n)
    (hwf : C.WellFormed) (y : Fin m → Bool) :
    (C.restrictZeroPad hmn).eval y =
      C.eval (fun i : Fin n => if h : i.1 < m then y ⟨i.1, h⟩ else false) := by
  let x : Fin n → Bool := fun i => if h : i.1 < m then y ⟨i.1, h⟩ else false
  have hstrong : ∀ i (hi : i < C.gates.length),
      (MonDAG.evalAll (C.restrictZeroPad hmn).gates y).getD i false =
        (MonDAG.evalAll C.gates x).getD i false ∧
      (MonDAG.evalAll (C.restrictZeroPad hmn).gates y).getD i true =
        (MonDAG.evalAll C.gates x).getD i true := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        intro hi
        have hi' : i < (C.restrictZeroPad hmn).gates.length := by
          simpa [MonDAG.restrictZeroPad] using hi
        have hl1 : i < (MonDAG.evalAll (C.restrictZeroPad hmn).gates y).length := by
          unfold MonDAG.evalAll; rw [foldl_append_length]; simp [MonDAG.restrictZeroPad]; omega
        have hl2 : i < (MonDAG.evalAll C.gates x).length := by
          unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
        have hcore : (MonDAG.evalAll (C.restrictZeroPad hmn).gates y)[i]'hl1 =
            (MonDAG.evalAll C.gates x)[i]'hl2 := by
          rw [monDAG_evalAll_getElem (C.restrictZeroPad hmn) (monDAG_restrictZeroPad_wf hmn C hwf) y i hi',
            monDAG_evalAll_getElem C hwf x i hi]
          unfold MonDAGGate.evalStep
          simp only [MonDAG.restrictZeroPad, List.getElem_map]
          cases hisOr : (C.gates[i]'hi).isOr
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hzero : (C.gates[i]'hi).vars.any (fun v => decide (m ≤ v.1)) = true
            · simp only [hzero, ↓reduceIte, List.any_nil, Bool.or_self]
              rw [List.any_eq_true] at hzero
              rcases hzero with ⟨v, hv, hge⟩
              have hge' : m ≤ v.1 := of_decide_eq_true hge
              have hall0 : (C.gates[i]'hi).vars.all x = false := by
                rw [List.all_eq_false]
                exact ⟨v, hv, by simp [x, show ¬ v.1 < m by omega]⟩
              simp [hall0]
            · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
              have hv_eq : ((C.gates[i]'hi).vars.filterMap fun v =>
                  if h : v.1 < m then some ⟨v.1, h⟩ else none).all y =
                  (C.gates[i]'hi).vars.all x := by
                apply Bool.eq_iff_iff.mpr
                rw [List.all_eq_true, List.all_eq_true]
                constructor
                · intro hall v hv
                  have hlt : v.1 < m := by
                    by_contra hge
                    apply hzero
                    exact List.any_eq_true.mpr ⟨v, hv, decide_eq_true (by omega)⟩
                  have h1 := hall ⟨v.1, hlt⟩ (List.mem_filterMap.mpr ⟨v, hv, by simp [hlt]⟩)
                  simpa [x, hlt] using h1
                · intro hall u hu
                  rcases List.mem_filterMap.mp hu with ⟨v, hv, hvSome⟩
                  by_cases hlt : v.1 < m
                  · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hvSome
                    subst hvSome
                    simpa [x, hlt] using hall v hv
                  · simp [hlt] at hvSome
              have hw_eq : (C.gates[i]'hi).wires.all
                  (fun j => (MonDAG.evalAll (C.restrictZeroPad hmn).gates y).getD j true) =
                  (C.gates[i]'hi).wires.all (fun j => (MonDAG.evalAll C.gates x).getD j true) :=
                list_all_congr_eq _ (fun j hj => (ih j (hwf.1 i hi j hj) (lt_trans (hwf.1 i hi j hj) hi)).2)
              change (((C.gates[i]'hi).vars.filterMap fun v =>
                  if h : v.1 < m then some ⟨v.1, h⟩ else none).all y &&
                (C.gates[i]'hi).wires.all
                  (fun j => (MonDAG.evalAll (C.restrictZeroPad hmn).gates y).getD j true)) = _
              rw [hv_eq, hw_eq]
          · simp only [↓reduceIte]
            have hv_eq : ((C.gates[i]'hi).vars.filterMap fun v =>
                if h : v.1 < m then some ⟨v.1, h⟩ else none).any y =
                (C.gates[i]'hi).vars.any x := by
              apply Bool.eq_iff_iff.mpr
              rw [List.any_eq_true, List.any_eq_true]
              constructor
              · rintro ⟨u, hu, huy⟩
                rcases List.mem_filterMap.mp hu with ⟨v, hv, hvSome⟩
                by_cases hlt : v.1 < m
                · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hvSome
                  subst hvSome
                  exact ⟨v, hv, by simpa [x, hlt] using huy⟩
                · simp [hlt] at hvSome
              · rintro ⟨v, hv, hvx⟩
                by_cases hlt : v.1 < m
                · refine ⟨⟨v.1, hlt⟩, List.mem_filterMap.mpr ⟨v, hv, by simp [hlt]⟩, ?_⟩
                  simpa [x, hlt] using hvx
                · simp [x, hlt] at hvx
            have hw_eq : (C.gates[i]'hi).wires.any
                (fun j => (MonDAG.evalAll (C.restrictZeroPad hmn).gates y).getD j false) =
                (C.gates[i]'hi).wires.any (fun j => (MonDAG.evalAll C.gates x).getD j false) :=
              list_any_congr_eq _ (fun j hj => (ih j (hwf.1 i hi j hj) (lt_trans (hwf.1 i hi j hj) hi)).1)
            change (((C.gates[i]'hi).vars.filterMap fun v =>
                if h : v.1 < m then some ⟨v.1, h⟩ else none).any y ||
              (C.gates[i]'hi).wires.any
                (fun j => (MonDAG.evalAll (C.restrictZeroPad hmn).gates y).getD j false)) = _
            rw [hv_eq, hw_eq]
        constructor <;>
        · simp only [List.getD, List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
            Option.getD_some]
          exact hcore
  unfold MonDAG.eval
  by_cases hout : C.output < C.gates.length
  · exact (hstrong C.output hout).1
  · have hl1 : ¬ C.output < (MonDAG.evalAll (C.restrictZeroPad hmn).gates y).length := by
      unfold MonDAG.evalAll; rw [foldl_append_length]; simp [MonDAG.restrictZeroPad]; omega
    have hl2 : ¬ C.output < (MonDAG.evalAll C.gates
        (fun i : Fin n => if h : i.1 < m then y ⟨i.1, h⟩ else false)).length := by
      unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
    have houtEq : (C.restrictZeroPad hmn).output = C.output := rfl
    rw [houtEq]
    simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hl1),
      List.getElem?_eq_none (Nat.le_of_not_lt hl2), Option.getD_none]


end PNP.Boppana86
