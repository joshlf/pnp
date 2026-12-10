/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GIP21PseudodetTreeResCore
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# GIP '21 Average-Case Pseudodeterministic Query Complexity (`Section 6`)

This module formalizes Section 6 of Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi, and
Rahul Santhanam (*"On the Pseudo-Deterministic Query Complexity of NP Search Problems"*, *CCC
2021*, LIPIcs Vol. 200, Art. 36, pp. 36:1–36:22, `https://doi.org/10.4230/LIPIcs.CCC.2021.36`),
incorporating the verified `[GIP21-E7]` repairs:

1. **Average-Case Query Models (`Definition 24`):**
   - `ZeroErrorRandDT`, `SupportedOn`, `avgDetCost`, `avgRandCost`, `AvgDetSolvable`,
     `AvgZeroErrorSolvable`, `AvgZeroErrorPseudodetSolvable`, and `AvgBoundedPseudodetSolvable`.
2. **Proposition 25 (`proposition25_find1_avg_det`):**
   - `FIND1` has deterministic average-case query complexity `≤ Nat.clog 2 n + 1` over every
     input distribution `D` supported on `(find1Rel n hn).Dom`, contrasting sharply with its
     `Ω(√n)` worst-case pseudodeterministic lower bound (`theorem4_find1_separation`).
3. **Theorem 26 (`theorem26_zero_error_avg_collapse`, `[GIP21-E7]`):**
   - Average-case zero-error collapse `R_0^{avg} ↔ psP_0^{avg} ↔ D^{avg}` up to `O(log^2 n)` via
     `4 * Nat.clog 2 n` interleaved zero-error trees (`(5/6)^4 = 625/1296 < 1/2`) and exact dyadic
     `μ(x)` expectation domination (handling `μ(x) ∈ {1, 2}` directly).
4. **Theorems 27 & 28 and Proposition 29 (`[GIP21-E7]`):**
   - Elementary Hoeffding concentration (`cosh_le_exp_half_sq`, `hoeffding_sample_count_le`) and
     shared average-case metric reduction `metric_avg_pseudodet_of_amp_sampler`.
   - **Theorem 27 (`theorem27_hwe_avg_pseudodet`):** `ε`-HWE over `ℚ` is solvable on average over
     every distribution `D` in `O(log(n) / ε^2)` pseudodeterministic queries.
   - **Theorem 28 (`theorem28_metric_avg_pseudodet`, `[GIP21-E7]`):** Repaired `ε/12` metric
     ball-center amplification (`12 * (Nat.clog 2 n + 1)` trials, `(8/9)^6 < 1/2`), paired with a
     concrete 3-point metric witness (`gip21_e7_metric_ball_counterexample`) exhibiting the `3×`
     triangle-inequality inflation of an unscaled `ε/4` sampler.
   - **Proposition 29 (`proposition29_hwe_zero_error_avg_lb`):** Every full-support distribution
     `D` and `0 ≤ ε < 1/2` forces `≥ (2/3) * (1 - 2 * ε) * n` zero-error average-case queries for
     `ε`-HWE, separating `psP^{avg}` (`O(log n / ε^2)`) from `R_0^{avg}` / `psP_0^{avg}` (`Ω(n)`).

## References

- Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi, and Rahul Santhanam (2021), *On the
  Pseudo-Deterministic Query Complexity of NP Search Problems*, *36th Computational Complexity
  Conference (CCC 2021)*, LIPIcs Vol. 200, Art. 36, pp. 36:1–36:22,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.36`.
-/

set_option autoImplicit false

namespace PNP.GIP21PseudodetAvgCaseCore

open scoped BigOperators Classical
open Finset

open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryDT)
open PNP.DeterministicQueryLiftingCore (dtDepth)
open PNP.RandomizedQueryAndCommCore (FinDist RandDT)
open PNP.PigeonholeTreeResolution (PartialAssign emptyAssign assignSet assignSet_self assignSet_ne)
open PNP.GIP21PseudodetSearchAndFind1Core
open PNP.GIP21ExpanderXORAndColoringCore
open PNP.GIP21PseudodetTreeResCore

/-! ## Section 2: Average-Case Pseudodeterministic Query Complexity (Section 6, `[GIP21-E7]`) -/

section AverageCaseSimulations

/-- Kernel-checked `[GIP21-E7]` witnesses: `(5/6)^4 = 625/1296 < 1/2` (Theorem 26 `4 log n`
interleaving) and `(8/9)^6 = 262144/531441 < 1/2` (Theorem 28 `12 (clog + 1)` amplification). -/
theorem gip21_e7_amp_witness : 2 * 5 ^ 4 < 6 ^ 4 ∧ 2 * 8 ^ 6 < 9 ^ 6 := by decide

/-- Zero-error randomized query algorithm outputting `Option Out` (`none` = abort `⊥`, `some y` =
answer `y`). -/
abbrev ZeroErrorRandDT (n : Nat) (Out : Type) := FinDist (QueryDT (Fin n) Bool (Option Out))

/-- Support predicate for an input distribution `D : FinDist (Assignment n)` over domain `Dom`. -/
def SupportedOn {n : Nat} (D : FinDist (Assignment n)) (Dom : Assignment n → Prop) : Prop :=
  ∀ e ∈ D.entries, Dom e.2

/-- Average-case query complexity of a deterministic decision tree `t` over input distribution `D`. -/
def avgDetCost {n : Nat} {Out : Type} (D : FinDist (Assignment n))
    (t : QueryDT (Fin n) Bool Out) : ℝ :=
  D.expect fun x => (dtCost t x : ℝ)

/-- Average-case query complexity of a randomized decision tree `A` over input distribution `D`. -/
def avgRandCost {n : Nat} {β : Type} (D : FinDist (Assignment n))
    (A : FinDist (QueryDT (Fin n) Bool β)) : ℝ :=
  D.expect fun x => A.expect fun t => (dtCost t x : ℝ)

/-- **GIP '21 Definition 24 (Deterministic Average-Case Solvability):**
`rel` is solvable on average over `D` by a deterministic decision tree with expected cost `≤ q`. -/
def AvgDetSolvable {n : Nat} {Out : Type} (rel : PromiseSearchRel n Out)
    (D : FinDist (Assignment n)) (q : ℝ) : Prop :=
  ∃ t : QueryDT (Fin n) Bool Out,
    (∀ x, rel.Dom x → rel.Rel x (t.eval x)) ∧ avgDetCost D t ≤ q

/-- **GIP '21 Definition 24 (Zero-Error Randomized Average-Case Solvability):**
`rel` is solvable on average over `D` by a zero-error randomized decision tree with expected cost `≤ q`. -/
def AvgZeroErrorSolvable {n : Nat} {Out : Type} (rel : PromiseSearchRel n Out)
    (D : FinDist (Assignment n)) (q : ℝ) : Prop :=
  ∃ A : ZeroErrorRandDT n Out,
    (∀ x, rel.Dom x →
      (∀ e ∈ A.entries, 0 < e.1 → ∀ y, e.2.eval x = some y → rel.Rel x y) ∧
      (2 / 3 : ℝ) ≤ A.expect fun t => if (t.eval x).isSome then 1 else 0) ∧
    avgRandCost D A ≤ q

/-- **GIP '21 Definition 24 (Zero-Error Pseudodeterministic Average-Case Solvability):**
`rel` is solvable on average over `D` by a zero-error pseudodeterministic decision tree with
expected cost `≤ q`. -/
def AvgZeroErrorPseudodetSolvable {n : Nat} {Out : Type} (rel : PromiseSearchRel n Out)
    (D : FinDist (Assignment n)) (q : ℝ) : Prop :=
  ∃ (f : Assignment n → Out) (A : ZeroErrorRandDT n Out),
    (∀ x, rel.Dom x → rel.Rel x (f x)) ∧
    (∀ x, rel.Dom x →
      (∀ e ∈ A.entries, 0 < e.1 → ∀ y, e.2.eval x = some y → y = f x) ∧
      (2 / 3 : ℝ) ≤ A.expect fun t => if (t.eval x).isSome then 1 else 0) ∧
    avgRandCost D A ≤ q

/-- **GIP '21 Definition 24 (Bounded-Error Pseudodeterministic Average-Case Solvability):**
`rel` is solvable on average over `D` by a `1/3`-error pseudodeterministic decision tree with
expected cost `≤ q`. -/
def AvgBoundedPseudodetSolvable {n : Nat} {Out : Type} (rel : PromiseSearchRel n Out)
    (D : FinDist (Assignment n)) (q : ℝ) : Prop :=
  ∃ (f : Assignment n → Out) (A : RandDT n Out),
    (∀ x, rel.Dom x → rel.Rel x (f x)) ∧
    (∀ x, rel.Dom x → A.fnErrProb f x ≤ 1 / 3) ∧
    avgRandCost D A ≤ q

/-- Deterministic decision tree scanning a list `L : List (Fin n)` of coordinates and returning the
first index with `x i = true` (falling back to `dflt`). -/
def scanForOneDT {n : Nat} (dflt : Fin n) : List (Fin n) → QueryDT (Fin n) Bool (Fin n)
  | [] => .leaf dflt
  | i :: rest => .branch i fun b => if b then .leaf i else scanForOneDT dflt rest

/-- If `L` contains some `i` with `x i = true`, then `scanForOneDT dflt L` returns a `1`-index
in at most `L.length` queries. -/
theorem scanForOneDT_spec {n : Nat} (dflt : Fin n) (L : List (Fin n)) (x : Assignment n)
    (hex : ∃ i ∈ L, x i = true) :
    x ((scanForOneDT dflt L).eval x) = true ∧ dtCost (scanForOneDT dflt L) x ≤ L.length := by
  induction L with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons i rest ih =>
      dsimp only [scanForOneDT, QueryDT.eval, dtCost]
      cases hxi : x i with
      | true =>
          simp only [↓reduceIte, QueryDT.eval, dtCost, hxi, List.length_cons]
          exact ⟨trivial, by omega⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hex' : ∃ j ∈ rest, x j = true := by
            rcases hex with ⟨j, hj, hjx⟩
            rcases List.mem_cons.mp hj with rfl | h2
            · rw [hxi] at hjx; cases hjx
            · exact ⟨j, h2, hjx⟩
          obtain ⟨h1, h2⟩ := ih hex'
          exact ⟨h1, by omega⟩

/-- If `L₁` contains some `1`-index of `x`, `scanForOneDT dflt (L₁ ++ L₂)` stops within `L₁.length`
queries. -/
theorem scanForOneDT_append_cost {n : Nat} (dflt : Fin n) (L₁ L₂ : List (Fin n)) (x : Assignment n)
    (hex : ∃ i ∈ L₁, x i = true) :
    dtCost (scanForOneDT dflt (L₁ ++ L₂)) x ≤ L₁.length := by
  induction L₁ with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons i rest ih =>
      dsimp only [List.cons_append, scanForOneDT, dtCost]
      cases hxi : x i with
      | true => simp [dtCost]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hex' : ∃ j ∈ rest, x j = true := by
            rcases hex with ⟨j, hj, hjx⟩
            rcases List.mem_cons.mp hj with rfl | h2
            · rw [hxi] at hjx; cases hjx
            · exact ⟨j, h2, hjx⟩
          have := ih hex'; omega

/-- **GIP '21 Proposition 25 (`FIND1` Average-Case Deterministic Complexity `≤ Nat.clog 2 n + 1`):**
For every `n ≥ 1` and every distribution `D` supported on the domain of `FIND1 n`, there is a
deterministic decision tree solving `FIND1 n` on every domain input with expected query complexity
at most `Nat.clog 2 n + 1` over `D`. -/
theorem proposition25_find1_avg_det {n : Nat} (hn : 1 ≤ n)
    (D : FinDist (Assignment n)) (hsupp : SupportedOn D (find1Rel n hn).Dom) :
    AvgDetSolvable (find1Rel n hn) D ((Nat.clog 2 n : ℝ) + 1) := by
  classical
  let L := Nat.clog 2 n
  have hn_le_pow : n ≤ 2 ^ L := Nat.le_pow_clog (b := 2) (by decide) n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Sample `B : Fin L → Fin n` uniformly with replacement; for every `x` in Dom, miss prob ≤ 1/n.
  have hmiss_x : ∀ x : Assignment n, (find1Rel n hn).Dom x →
      ((Finset.univ.filter fun B : Fin L → Fin n => ∀ a : Fin L, x (B a) = false).card : ℝ) ≤
        (1 / (n : ℝ)) * (n : ℝ) ^ L := by
    intro x hx
    let zeros : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x i = false
    have hzeros_le : 2 * zeros.card ≤ n := by
      have hdisj : Disjoint zeros (Finset.univ.filter fun i : Fin n => x i = true) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
      have hunion : zeros ∪ (Finset.univ.filter fun i : Fin n => x i = true) = Finset.univ := by
        ext i; simp only [zeros, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; cases x i <;> simp
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
      dsimp only [find1Rel, hammingWt] at hx
      omega
    have hcard_eq : (Finset.univ.filter fun B : Fin L → Fin n => ∀ a : Fin L, x (B a) = false).card =
        zeros.card ^ L := by
      have hbij : (Finset.univ.filter fun B : Fin L → Fin n => ∀ a : Fin L, x (B a) = false).card =
          Fintype.card (Fin L → zeros) := by
        refine Finset.card_bij
          (fun B hB a => ⟨B a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2 a⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => funext fun a => congrArg Subtype.val (congrFun h a))
          (fun τ _ => ⟨fun a => (τ a).val,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (Finset.mem_filter.mp (τ a).property).2⟩,
            funext fun a => Subtype.ext rfl⟩)
      rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [hcard_eq]
    have hz_half : (zeros.card : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      have : (2 : ℝ) * (zeros.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hzeros_le
      linarith
    have hpow2 : (1 / 2 : ℝ) ^ L ≤ 1 / (n : ℝ) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) hn_pos]
      exact_mod_cast hn_le_pow
    calc ((zeros.card ^ L : Nat) : ℝ)
        = (zeros.card : ℝ) ^ L := by push_cast; rfl
      _ ≤ ((1 / 2 : ℝ) * (n : ℝ)) ^ L := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_half L
      _ = (1 / 2 : ℝ) ^ L * (n : ℝ) ^ L := by rw [mul_pow]
      _ ≤ (1 / (n : ℝ)) * (n : ℝ) ^ L := mul_le_mul_of_nonneg_right hpow2 (by positivity)
  -- Averaging over `B : Fin L → Fin n` finds a fixed `B` with `Pr_D[miss(B, x)] ≤ 1 / n`.
  have hsum_avg : ∑ B : Fin L → Fin n, D.expect (fun x => if ∀ a : Fin L, x (B a) = false then 1 else 0) ≤
      (1 / (n : ℝ)) * (n : ℝ) ^ L := by
    rw [← finDist_expect_finset_sum]
    have hpt : ∀ e ∈ D.entries,
        (∑ B : Fin L → Fin n, if ∀ a : Fin L, e.2 (B a) = false then (1 : ℝ) else 0) ≤
          (1 / (n : ℝ)) * (n : ℝ) ^ L := by
      intro e he
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hmiss_x e.2 (hsupp e he)
    have hle := FinDist.expect_le_expect D
      (f := fun x => ∑ B : Fin L → Fin n, if ∀ a : Fin L, x (B a) = false then (1 : ℝ) else 0)
      (g := fun _ => (1 / (n : ℝ)) * (n : ℝ) ^ L) hpt
    rwa [finDist_expect_const] at hle
  have hex_B : ∃ B : Fin L → Fin n,
      D.expect (fun x => if ∀ a : Fin L, x (B a) = false then 1 else 0) ≤ 1 / (n : ℝ) := by
    by_contra hall
    push Not at hall
    have hgt : (1 / (n : ℝ)) * (n : ℝ) ^ L <
        ∑ B : Fin L → Fin n, D.expect (fun x => if ∀ a : Fin L, x (B a) = false then 1 else 0) := by
      have hne : (Finset.univ : Finset (Fin L → Fin n)).Nonempty :=
        ⟨fun _ => ⟨0, hn⟩, Finset.mem_univ _⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hne fun B _ => hall B
      have hconst : ∑ _B : Fin L → Fin n, (1 / (n : ℝ)) = (1 / (n : ℝ)) * (n : ℝ) ^ L := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_comm]; push_cast; rfl
      rwa [hconst] at hlt
    linarith
  obtain ⟨B, hB⟩ := hex_B
  let rawT := scanForOneDT ⟨0, hn⟩ (List.ofFn B ++ List.finRange n)
  let t := dtPrune (emptyAssign n) rawT
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    rw [dtPrune_eval (emptyAssign n) rawT x fun _ _ h => by cases h]
    have hex1 : ∃ i ∈ List.ofFn B ++ List.finRange n, x i = true := by
      have hpos : 0 < hammingWt x := by dsimp only [find1Rel] at hx; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, List.mem_append_right _ (List.mem_finRange i), (Finset.mem_filter.mp hi).2⟩
    exact (scanForOneDT_spec ⟨0, hn⟩ _ x hex1).1
  · dsimp only [avgDetCost]
    have hpt : ∀ e ∈ D.entries,
        (dtCost t e.2 : ℝ) ≤ (L : ℝ) + (n : ℝ) * if ∀ a : Fin L, e.2 (B a) = false then 1 else 0 := by
      intro e _
      split_ifs with hall
      · rw [mul_one]
        have hc : (dtCost t e.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast dtPrune_empty_cost_le_n rawT e.2
        have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
        linarith
      · rw [mul_zero, add_zero]
        push Not at hall
        obtain ⟨a, ha⟩ := hall
        have haT : e.2 (B a) = true := by cases h : e.2 (B a) <;> simp_all
        have hcost : dtCost t e.2 ≤ L :=
          (dtPrune_cost_le (emptyAssign n) rawT e.2 fun _ _ h => by cases h).trans
            ((scanForOneDT_append_cost ⟨0, hn⟩ (List.ofFn B) (List.finRange n) e.2
              ⟨B a, List.mem_ofFn.mpr ⟨a, rfl⟩, haT⟩).trans (by simp))
        exact_mod_cast hcost
    have hle := FinDist.expect_le_expect D (f := fun x => (dtCost t x : ℝ))
      (g := fun x => (L : ℝ) + (n : ℝ) * if ∀ a : Fin L, x (B a) = false then 1 else 0) hpt
    rw [finDist_expect_add, finDist_expect_const, FinDist.expect_const_mul] at hle
    have hmul : (n : ℝ) * D.expect (fun x => if ∀ a : Fin L, x (B a) = false then 1 else 0) ≤ 1 := by
      calc (n : ℝ) * D.expect (fun x => if ∀ a : Fin L, x (B a) = false then 1 else 0)
          ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hB (le_of_lt hn_pos)
        _ = 1 := by field_simp [ne_of_gt hn_pos]
    linarith

/-- Full-query deterministic fallback decision tree evaluating an arbitrary total function
`f : Assignment n → Out` by reading all `n` coordinates in order. -/
def fullScanDT {n : Nat} {Out : Type} (f : Assignment n → Out) :
    List (Fin n) → Assignment n → QueryDT (Fin n) Bool Out
  | [], a => .leaf (f a)
  | v :: vs, a =>
      .branch v fun b => fullScanDT f vs (Function.update a v b)

/-- `fullScanDT f (List.finRange n) (fun _ => false)` computes `f x` on every `x : Assignment n`. -/
theorem fullScanDT_eval {n : Nat} {Out : Type} (f : Assignment n → Out) (x : Assignment n) :
    (fullScanDT f (List.finRange n) (fun _ => false)).eval x = f x := by
  have hgen : ∀ (V : List (Fin n)) (a : Assignment n),
      (∀ u, u ∉ V → a u = x u) → (fullScanDT f V a).eval x = f x := by
    intro V
    induction V with
    | nil =>
        intro a ha
        have heq : a = x := funext fun u => ha u (by simp)
        simp [fullScanDT, QueryDT.eval, heq]
    | cons v vs ih =>
        intro a ha
        dsimp only [fullScanDT, QueryDT.eval]
        refine ih (Function.update a v (x v)) fun u hu => ?_
        by_cases huv : u = v
        · subst huv; simp
        · rw [Function.update_of_ne huv]
          exact ha u fun hm => by
            rcases List.mem_cons.mp hm with rfl | h2
            · exact huv rfl
            · exact hu h2
  exact hgen (List.finRange n) (fun _ => false) fun u hu => absurd (List.mem_finRange u) hu

/-- Round-robin interleaved simulation of a queue of zero-error trees with deterministic fallback `fb`. -/
def interleaveAux {n : Nat} {Out : Type} (fb : QueryDT (Fin n) Bool Out) :
    Nat → List (QueryDT (Fin n) Bool (Option Out)) → QueryDT (Fin n) Bool Out
  | 0, _ => fb
  | _ + 1, [] => fb
  | _ + 1, (.leaf (some y)) :: _ => .leaf y
  | fuel + 1, (.leaf none) :: rest => interleaveAux fb fuel rest
  | fuel + 1, (.branch v k) :: rest =>
      .branch v fun b => interleaveAux fb fuel (rest ++ [k b])

/-- Soundness of `interleaveAux`: if every queued tree is zero-error sound on `x` and `fb` solves `x`,
then `(interleaveAux fb fuel ts).eval x` satisfies `rel.Rel x _`. -/
theorem interleaveAux_sound {n : Nat} {Out : Type} (rel : PromiseSearchRel n Out)
    (fb : QueryDT (Fin n) Bool Out) (x : Assignment n) (hfb : rel.Rel x (fb.eval x)) :
    ∀ (fuel : Nat) (ts : List (QueryDT (Fin n) Bool (Option Out))),
      (∀ t ∈ ts, ∀ y, t.eval x = some y → rel.Rel x y) →
      rel.Rel x ((interleaveAux fb fuel ts).eval x)
  | 0, _, _ => hfb
  | _ + 1, [], _ => hfb
  | _ + 1, (.leaf (some y)) :: _, hts => hts (.leaf (some y)) List.mem_cons_self y rfl
  | fuel + 1, (.leaf none) :: rest, hts =>
      interleaveAux_sound rel fb x hfb fuel rest fun t ht => hts t (List.mem_cons_of_mem _ ht)
  | fuel + 1, (.branch v k) :: rest, hts => by
      dsimp only [interleaveAux, QueryDT.eval]
      refine interleaveAux_sound rel fb x hfb fuel (rest ++ [k (x v)]) fun t ht y hy => ?_
      rcases List.mem_append.mp ht with hr | hs
      · exact hts t (List.mem_cons_of_mem _ hr) y hy
      · rcases List.mem_singleton.mp hs with rfl
        exact hts (.branch v k) List.mem_cons_self y hy

/-- Exact fuel-indexed round-robin cost bound tracking
`pre.length + (pre.length + 1 + suf.length) * dtCost t x + 1 ≤ fuel`. -/
theorem interleaveAux_cost_le_exact {n : Nat} {Out : Type} (fb : QueryDT (Fin n) Bool Out)
    (x : Assignment n) :
    ∀ (fuel : Nat) (pre suf : List (QueryDT (Fin n) Bool (Option Out)))
      (t : QueryDT (Fin n) Bool (Option Out)),
      (t.eval x).isSome = true →
      pre.length + (pre.length + 1 + suf.length) * dtCost t x + 1 ≤ fuel →
      dtCost (interleaveAux fb fuel (pre ++ t :: suf)) x ≤
        pre.length + (pre.length + 1 + suf.length) * dtCost t x
  | 0, pre, suf, t, _, hfuel => by omega
  | fuel + 1, [], suf, t, hsome, hfuel => by
      cases t with
      | leaf o =>
          cases o with
          | none => simp [QueryDT.eval] at hsome
          | some y => simp [interleaveAux, dtCost]
      | branch v k =>
          dsimp only [List.nil_append, interleaveAux, dtCost]
          have hsome' : ((k (x v)).eval x).isSome = true := hsome
          have hfuel' : suf.length + (suf.length + 1 + 0) * dtCost (k (x v)) x + 1 ≤ fuel := by
            simp only [List.length_nil, dtCost] at hfuel
            have hring : 0 + (0 + 1 + suf.length) * (1 + dtCost (k (x v)) x) =
                suf.length + (suf.length + 1 + 0) * dtCost (k (x v)) x + 1 := by ring
            omega
          have ih := interleaveAux_cost_le_exact fb x fuel suf [] (k (x v)) hsome' hfuel'
          have hsub : suf ++ [k (x v)] = suf ++ k (x v) :: [] := rfl
          rw [hsub]
          simp only [List.length_nil] at ih ⊢
          have hring : 1 + (suf.length + (suf.length + 1 + 0) * dtCost (k (x v)) x) =
              0 + (0 + 1 + suf.length) * (1 + dtCost (k (x v)) x) := by ring
          omega
  | fuel + 1, hd :: rest, suf, t, hsome, hfuel => by
      cases hd with
      | leaf o =>
          cases o with
          | some y => simp [interleaveAux, dtCost]
          | none =>
              dsimp only [List.cons_append, interleaveAux]
              have hmul : (rest.length + 1 + suf.length) * dtCost t x ≤
                  (rest.length + 1 + 1 + suf.length) * dtCost t x :=
                Nat.mul_le_mul_right _ (by omega)
              have hfuel' : rest.length + (rest.length + 1 + suf.length) * dtCost t x + 1 ≤ fuel := by
                simp only [List.length_cons] at hfuel; omega
              have ih := interleaveAux_cost_le_exact fb x fuel rest suf t hsome hfuel'
              simp only [List.length_cons]; omega
      | branch v k =>
          dsimp only [List.cons_append, interleaveAux, dtCost]
          have hassoc : rest ++ t :: suf ++ [k (x v)] = rest ++ t :: (suf ++ [k (x v)]) := by
            simp [List.append_assoc]
          rw [hassoc]
          have hfuel' : rest.length + (rest.length + 1 + (suf ++ [k (x v)]).length) * dtCost t x + 1 ≤ fuel := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hfuel ⊢
            have heq : rest.length + 1 + (suf.length + (0 + 1)) = rest.length + 1 + 1 + suf.length := by omega
            rw [heq]; omega
          have ih := interleaveAux_cost_le_exact fb x fuel rest (suf ++ [k (x v)]) t hsome hfuel'
          simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢
          have heq : rest.length + 1 + (suf.length + (0 + 1)) = rest.length + 1 + 1 + suf.length := by omega
          rw [heq] at ih; omega

/-- Dyadic sum domination for `1 ≤ μ ≤ 2 ^ L`:
`μ ≤ 1 + ∑_{i ∈ range L} (if 2 ^ i < μ then 2 ^ i else 0)` (handles `μ ∈ {1, 2}` directly!). -/
private theorem nat_le_one_add_dyadic_sum : ∀ (L μ : Nat), 1 ≤ μ → μ ≤ 2 ^ L →
    μ ≤ 1 + ∑ i ∈ Finset.range L, if 2 ^ i < μ then 2 ^ i else 0
  | 0, μ, h1, hle => by simp at hle ⊢; omega
  | L + 1, μ, h1, hle => by
      rw [Finset.sum_range_succ]
      by_cases hgt : 2 ^ L < μ
      · simp only [hgt, ↓reduceIte]
        have hall : ∀ i ∈ Finset.range L, 2 ^ i < μ := fun i hi =>
          lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hi)) (le_of_lt hgt)
        have hsum : ∑ i ∈ Finset.range L, (if 2 ^ i < μ then 2 ^ i else 0) =
            ∑ i ∈ Finset.range L, 2 ^ i :=
          Finset.sum_congr rfl fun i hi => by simp [hall i hi]
        have hgeom : 1 + ∑ i ∈ Finset.range L, 2 ^ i = 2 ^ L := by
          clear h1 hle hgt hall hsum
          induction L with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega
        rw [hsum]
        rw [Nat.pow_succ] at hle
        omega
      · simp only [hgt, ↓reduceIte, add_zero]
        exact nat_le_one_add_dyadic_sum L μ h1 (Nat.le_of_not_lt hgt)

/-- `k`-fold independent product distribution `finDistPow D k : FinDist (Fin k → α)`. -/
def finDistPow {α : Type} (D : FinDist α) : (k : Nat) → FinDist (Fin k → α)
  | 0 =>
      { entries := [(1, fun i => Fin.elim0 i)]
        nonneg := by intro e he; rcases List.mem_singleton.mp he with rfl; norm_num
        sum_one := by simp }
  | k + 1 =>
      (finDistProd D (finDistPow D k)).map fun p => Fin.cons p.1 p.2

/-- Every entry `f` of `finDistPow D k` with positive weight maps every `i : Fin k` to an element
occurring with positive weight in `D.entries`. -/
theorem finDistPow_mem_pos {α : Type} (D : FinDist α) :
    ∀ (k : Nat) (e : ℝ × (Fin k → α)), e ∈ (finDistPow D k).entries → 0 < e.1 →
      ∀ i : Fin k, ∃ e₀ ∈ D.entries, 0 < e₀.1 ∧ e₀.2 = e.2 i
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, e, he, hpos, i => by
      dsimp only [finDistPow, FinDist.map, finDistProd] at he
      rcases List.mem_map.mp he with ⟨e', he', rfl⟩
      rcases List.mem_flatMap.mp he' with ⟨e1, he1, h2⟩
      rcases List.mem_map.mp h2 with ⟨e2, he2, rfl⟩
      have h1nn := D.nonneg e1 he1
      have h2nn := (finDistPow D k).nonneg e2 he2
      have h1pos : 0 < e1.1 := by nlinarith
      have h2pos : 0 < e2.1 := by nlinarith
      refine Fin.cases ?_ ?_ i
      · exact ⟨e1, he1, h1pos, rfl⟩
      · intro j
        simpa using finDistPow_mem_pos D k e2 he2 h2pos j

/-- Independent product factorization for `finDistPow`:
`E_{f ~ D^k}[∏ i : Fin k, g (f i)] = (E_{a ~ D}[g a]) ^ k`. -/
theorem finDistPow_expect_prod {α : Type} (D : FinDist α) (g : α → ℝ) :
    ∀ k : Nat, (finDistPow D k).expect (fun f => ∏ i : Fin k, g (f i)) = (D.expect g) ^ k
  | 0 => by simp [finDistPow, FinDist.expect]
  | k + 1 => by
      dsimp only [finDistPow]
      rw [FinDist.expect_map, finDistProd_expect]
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hinner : ∀ a : α,
          (finDistPow D k).expect (fun f => g a * ∏ i : Fin k, g (f i)) =
            g a * (D.expect g) ^ k := by
        intro a
        rw [FinDist.expect_const_mul, finDistPow_expect_prod D g k]
      simp_rw [hinner]
      have hmul_r : D.expect (fun a => g a * (D.expect g) ^ k) =
          D.expect g * (D.expect g) ^ k := by
        have : (fun a => g a * (D.expect g) ^ k) = fun a => (D.expect g) ^ k * g a :=
          funext fun a => mul_comm _ _
        rw [this, FinDist.expect_const_mul, mul_comm]
      rw [hmul_r, pow_succ']

/-- Averaging existence lemma on any `FinDist`: if `D.expect f ≤ c`, there exists an entry `e ∈ D.entries`
with `0 < e.1` and `f e.2 ≤ c`. -/
theorem finDist_exists_pos_le {α : Type} (D : FinDist α) (f : α → ℝ) (c : ℝ)
    (hle : D.expect f ≤ c) : ∃ e ∈ D.entries, 0 < e.1 ∧ f e.2 ≤ c := by
  by_contra hall
  push Not at hall
  have hge_all : ∀ L : List (ℝ × α), (∀ e ∈ L, 0 ≤ e.1) → (∀ e ∈ L, 0 < e.1 → c < f e.2) →
      (L.map Prod.fst).sum * c ≤ (L.map fun e => e.1 * f e.2).sum := by
    intro L; induction L with
    | nil => intro _ _; simp
    | cons e rest ih =>
        intro hnnL hgtL; simp only [List.map_cons, List.sum_cons]
        have hstep : e.1 * c ≤ e.1 * f e.2 := by
          rcases eq_or_lt_of_le (hnnL e List.mem_cons_self) with he0 | hep
          · rw [← he0]; simp
          · exact mul_le_mul_of_nonneg_left (le_of_lt (hgtL e List.mem_cons_self hep)) (le_of_lt hep)
        have hrest := ih (fun y hy => hnnL y (List.mem_cons_of_mem e hy))
          (fun y hy => hgtL y (List.mem_cons_of_mem e hy))
        linarith
  have hgt_all : ∀ L : List (ℝ × α), (∀ e ∈ L, 0 ≤ e.1) → (∀ e ∈ L, 0 < e.1 → c < f e.2) →
      0 < (L.map Prod.fst).sum → (L.map Prod.fst).sum * c < (L.map fun e => e.1 * f e.2).sum := by
    intro L; induction L with
    | nil => intro _ _ h; simp at h
    | cons e rest ih =>
        intro hnnL hgtL hpos; simp only [List.map_cons, List.sum_cons] at hpos ⊢
        rcases eq_or_lt_of_le (hnnL e List.mem_cons_self) with he0 | hep
        · rw [← he0, zero_add] at hpos
          rw [← he0, zero_add, zero_mul, zero_add]
          exact ih (fun y hy => hnnL y (List.mem_cons_of_mem e hy))
            (fun y hy => hgtL y (List.mem_cons_of_mem e hy)) hpos
        · have h1 : e.1 * c < e.1 * f e.2 := mul_lt_mul_of_pos_left (hgtL e List.mem_cons_self hep) hep
          have h2 := hge_all rest (fun y hy => hnnL y (List.mem_cons_of_mem e hy))
            (fun y hy => hgtL y (List.mem_cons_of_mem e hy))
          linarith
  have hlt := hgt_all D.entries D.nonneg hall (by rw [D.sum_one]; norm_num)
  rw [D.sum_one, one_mul] at hlt
  exact absurd hle (not_le_of_gt hlt)

/-- **GIP '21 Theorem 26 (Average-Case Zero-Error Collapse `R_0^{avg} ↔ psP_0^{avg} ↔ D^{avg}`,
`[GIP21-E7]`):**
For every `n ≥ 1`, every total/promise search problem `rel : PromiseSearchRel n Out`, and every
distribution `D` supported on `rel.Dom`:
1. `AvgDetSolvable rel D r → AvgZeroErrorPseudodetSolvable rel D r`;
2. `AvgZeroErrorPseudodetSolvable rel D r → AvgZeroErrorSolvable rel D r`;
3. `AvgZeroErrorSolvable rel D r → AvgDetSolvable rel D (12 * L * (L + 1) * max r 1 + 1)`,
   where `L = Nat.clog 2 n` (`O(r · log^2 n)`). -/
theorem theorem26_zero_error_avg_collapse {n : Nat} {Out : Type} (hn : 1 ≤ n)
    (rel : PromiseSearchRel n Out) (D : FinDist (Assignment n)) (hsupp : SupportedOn D rel.Dom)
    (r : ℝ) :
    (AvgDetSolvable rel D r → AvgZeroErrorPseudodetSolvable rel D r) ∧
    (AvgZeroErrorPseudodetSolvable rel D r → AvgZeroErrorSolvable rel D r) ∧
    (AvgZeroErrorSolvable rel D r →
      AvgDetSolvable rel D (12 * (Nat.clog 2 n : ℝ) * ((Nat.clog 2 n : ℝ) + 1) * max r 1 + 1)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- (3) → (2): deterministic tree lifts to trivial zero-error pseudodeterministic distribution.
    rintro ⟨t, ht_sol, ht_cost⟩
    let tOpt : QueryDT (Fin n) Bool (Option Out) := dtBind t fun y => .leaf (some y)
    let A : ZeroErrorRandDT n Out :=
      { entries := [(1, tOpt)]
        nonneg := by intro e he; rcases List.mem_singleton.mp he with rfl; norm_num
        sum_one := by simp }
    refine ⟨t.eval, A, ht_sol, fun x _ => ⟨?_, ?_⟩, ?_⟩
    · intro e he _ y hy
      rcases List.mem_singleton.mp he with rfl
      simp only [tOpt, dtBind_eval, QueryDT.eval, Option.some.injEq] at hy
      exact hy.symm
    · dsimp only [A, FinDist.expect, tOpt]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
        dtBind_eval, QueryDT.eval, Option.isSome_some, ↓reduceIte]
      norm_num
    · have hcost_eq : ∀ x, dtCost tOpt x = dtCost t x := by
        intro x; dsimp only [tOpt]
        have hgen : ∀ (u : QueryDT (Fin n) Bool Out), dtCost (dtBind u fun y => .leaf (some y)) x = dtCost u x := by
          intro u; induction u with
          | leaf _ => rfl
          | branch v k ih => simp [dtBind, dtCost, ih]
        exact hgen t
      dsimp only [avgRandCost, A, FinDist.expect]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, hcost_eq]
      exact ht_cost
  · -- (2) → (1): zero-error pseudodeterministic implies zero-error randomized.
    rintro ⟨f, A, hf_sol, hA_sol, hA_cost⟩
    refine ⟨A, fun x hx => ⟨fun e he hpos y hy => ?_, (hA_sol x hx).2⟩, hA_cost⟩
    rw [(hA_sol x hx).1 e he hpos y hy]
    exact hf_sol x hx
  · -- (1) → (3): repaired interleaved `4 * Nat.clog 2 n` derandomization (`[GIP21-E7]`).
    rintro ⟨A0, hA0_sol, hA0_cost⟩
    let L := Nat.clog 2 n
    let K := 4 * L
    let r₀ : ℝ := max r 1
    have hr₀_ge1 : (1 : ℝ) ≤ r₀ := le_max_right r 1
    have hr₀_pos : (0 : ℝ) < r₀ := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_le_pow : n ≤ 2 ^ L := Nat.le_pow_clog (b := 2) (by decide) n
    -- Prune every tree in `A0` so every tree has `dtCost ≤ n` while preserving `eval` and `≤ dtCost`.
    let A : ZeroErrorRandDT n Out := A0.map (dtPrune (emptyAssign n))
    have hA_sound : ∀ x, rel.Dom x →
        (∀ e ∈ A.entries, 0 < e.1 → ∀ y, e.2.eval x = some y → rel.Rel x y) ∧
        (2 / 3 : ℝ) ≤ A.expect fun t => if (t.eval x).isSome then 1 else 0 := by
      intro x hx
      constructor
      · intro e he hpos y hy
        dsimp only [A, FinDist.map] at he
        rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
        rw [dtPrune_eval (emptyAssign n) e0.2 x fun _ _ h => by cases h] at hy
        exact (hA0_sol x hx).1 e0 he0 hpos y hy
      · dsimp only [A]
        rw [FinDist.expect_map]
        have heq : A0.expect (fun t => if ((dtPrune (emptyAssign n) t).eval x).isSome then (1 : ℝ) else 0) =
            A0.expect (fun t => if (t.eval x).isSome then (1 : ℝ) else 0) := by
          congr 1; funext t; rw [dtPrune_eval (emptyAssign n) t x fun _ _ h => by cases h]
        rw [heq]; exact (hA0_sol x hx).2
    have hA_cost_le : avgRandCost D A ≤ r₀ := by
      refine le_trans ?_ (hA0_cost.trans (le_max_left r 1))
      dsimp only [avgRandCost, A]
      refine FinDist.expect_le_expect D fun e _ => ?_
      rw [FinDist.expect_map]
      refine FinDist.expect_le_expect A0 fun e0 _ => ?_
      exact_mod_cast dtPrune_cost_le (emptyAssign n) e0.2 e.2 fun _ _ h => by cases h
    have hA_le_n : ∀ e ∈ A.entries, ∀ x, dtCost e.2 x ≤ n := by
      intro e he x
      dsimp only [A, FinDist.map] at he
      rcases List.mem_map.mp he with ⟨e0, _, rfl⟩
      exact dtPrune_empty_cost_le_n e0.2 x
    -- Define `t`-suitable tree and `t`-good input (`Pr_A[suitable] ≥ 1/6`).
    let suitable (t : Nat) (x : Assignment n) (tr : QueryDT (Fin n) Bool (Option Out)) : Prop :=
      (tr.eval x).isSome = true ∧ (dtCost tr x : ℝ) ≤ 2 * (t : ℝ) * r₀
    let tGood (t : Nat) (x : Assignment n) : Prop :=
      (1 / 6 : ℝ) ≤ A.expect fun tr => if suitable t x tr then 1 else 0
    -- Every `x ∈ Dom` is `n`-good because every pruned tree has `dtCost ≤ n ≤ 2 * n * r₀`.
    have hn_good : ∀ x, rel.Dom x → tGood n x := by
      intro x hx
      dsimp only [tGood]
      have hge : A.expect (fun tr => if (tr.eval x).isSome then (1 : ℝ) else 0) ≤
          A.expect (fun tr => if suitable n x tr then (1 : ℝ) else 0) := by
        refine FinDist.expect_le_expect A fun e he => ?_
        have hcn : (dtCost e.2 x : ℝ) ≤ 2 * (n : ℝ) * r₀ := by
          have h1 : (dtCost e.2 x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA_le_n e he x
          nlinarith
        by_cases hs : (e.2.eval x).isSome = true
        · have hsuit : suitable n x e.2 := ⟨hs, hcn⟩
          simp [hs, hsuit]
        · simp [hs]; split_ifs <;> norm_num
      linarith [(hA_sound x hx).2]
    -- Markov: for every `t ≥ 1`, `Pr_D[¬ tGood t x] ≤ 1 / t`.
    have hnot_good_prob : ∀ t : Nat, 1 ≤ t →
        D.expect (fun x => if ¬ tGood t x then 1 else 0) ≤ 1 / (t : ℝ) := by
      intro t ht1
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      have hpt : ∀ e ∈ D.entries,
          ((t : ℝ) * r₀) * (if ¬ tGood t e.2 then (1 : ℝ) else 0) ≤
            A.expect fun tr => (dtCost tr e.2 : ℝ) := by
        intro e he
        by_cases hg : tGood t e.2
        · simp only [hg, not_true_eq_false, ↓reduceIte, mul_zero]
          exact finDist_expect_nonneg A _ fun _ _ => Nat.cast_nonneg _
        · simp only [hg, not_false_eq_true, ↓reduceIte, mul_one]
          have hlt6 : A.expect (fun tr => if suitable t e.2 tr then (1 : ℝ) else 0) < 1 / 6 :=
            lt_of_not_ge hg
          have hge23 := (hA_sound e.2 (hsupp e he)).2
          have hbig : (1 / 2 : ℝ) ≤ A.expect fun tr =>
              if 2 * (t : ℝ) * r₀ < (dtCost tr e.2 : ℝ) then 1 else 0 := by
            have hptA : ∀ eA ∈ A.entries,
                (if (eA.2.eval e.2).isSome then (1 : ℝ) else 0) ≤
                  (if suitable t e.2 eA.2 then (1 : ℝ) else 0) +
                  (if 2 * (t : ℝ) * r₀ < (dtCost eA.2 e.2 : ℝ) then (1 : ℝ) else 0) := by
              intro eA _
              dsimp only [suitable]
              by_cases hs : (eA.2.eval e.2).isSome = true
              · by_cases hc : (dtCost eA.2 e.2 : ℝ) ≤ 2 * (t : ℝ) * r₀
                · simp [hs, hc, not_lt_of_ge hc]
                · have hgt : 2 * (t : ℝ) * r₀ < (dtCost eA.2 e.2 : ℝ) := lt_of_not_ge hc
                  simp [hs, hc, hgt]
              · simp [hs]; split_ifs <;> norm_num
            have hle := FinDist.expect_le_expect A
              (f := fun tr => if (tr.eval e.2).isSome then (1 : ℝ) else 0)
              (g := fun tr => (if suitable t e.2 tr then (1 : ℝ) else 0) +
                (if 2 * (t : ℝ) * r₀ < (dtCost tr e.2 : ℝ) then (1 : ℝ) else 0))
              hptA
            rw [finDist_expect_add] at hle
            linarith
          have hcost_ge : (2 * (t : ℝ) * r₀) *
              (A.expect fun tr => if 2 * (t : ℝ) * r₀ < (dtCost tr e.2 : ℝ) then 1 else 0) ≤
              A.expect fun tr => (dtCost tr e.2 : ℝ) := by
            rw [← FinDist.expect_const_mul]
            refine FinDist.expect_le_expect A fun eA _ => ?_
            by_cases hc : 2 * (t : ℝ) * r₀ < (dtCost eA.2 e.2 : ℝ)
            · simp only [hc, ↓reduceIte, mul_one]; exact le_of_lt hc
            · simp only [hc, ↓reduceIte, mul_zero]; exact Nat.cast_nonneg _
          have htr_nn : 0 ≤ 2 * (t : ℝ) * r₀ := by positivity
          have hlo := mul_le_mul_of_nonneg_left hbig htr_nn
          linarith
      have hexp := (FinDist.expect_le_expect D
        (f := fun x => ((t : ℝ) * r₀) * if ¬ tGood t x then (1 : ℝ) else 0)
        (g := fun x => A.expect fun tr => (dtCost tr x : ℝ))
        hpt).trans hA_cost_le
      rw [FinDist.expect_const_mul] at hexp
      rw [le_div_iff₀ ht_pos]
      nlinarith
    -- Define `μ(x) := Nat.find` of `t ≥ 1 ∧ tGood t x` (for `x ∈ Dom`, `1 ≤ μ x ≤ n`).
    let μ (x : Assignment n) : Nat :=
      if hx : rel.Dom x then Nat.find (⟨n, hn, hn_good x hx⟩ : ∃ t, 1 ≤ t ∧ tGood t x) else 1
    have hμ_spec : ∀ x, rel.Dom x → 1 ≤ μ x ∧ μ x ≤ n ∧ tGood (μ x) x ∧
        ∀ t, 1 ≤ t → t < μ x → ¬ tGood t x := by
      intro x hx
      dsimp only [μ]
      simp only [hx, ↓reduceDIte]
      have hs := Nat.find_spec (⟨n, hn, hn_good x hx⟩ : ∃ t, 1 ≤ t ∧ tGood t x)
      have hle := Nat.find_min' (⟨n, hn, hn_good x hx⟩ : ∃ t, 1 ≤ t ∧ tGood t x) ⟨hn, hn_good x hx⟩
      refine ⟨hs.1, hle, hs.2, fun t ht1 hlt => ?_⟩
      intro hg
      exact Nat.find_min (⟨n, hn, hn_good x hx⟩ : ∃ t, 1 ≤ t ∧ tGood t x) hlt ⟨ht1, hg⟩
    -- Sample `K = 4 * L` independent trees `B : Fin K → QueryDT ...` from `finDistPow A K`.
    let AK := finDistPow A K
    have hmiss_AK : ∀ x, rel.Dom x →
        AK.expect (fun B => if ∀ j : Fin K, ¬ suitable (μ x) x (B j) then 1 else 0) ≤ 1 / (n : ℝ) := by
      intro x hx
      have heq_prod : ∀ B : Fin K → QueryDT (Fin n) Bool (Option Out),
          (if ∀ j : Fin K, ¬ suitable (μ x) x (B j) then (1 : ℝ) else 0) =
            ∏ j : Fin K, if ¬ suitable (μ x) x (B j) then (1 : ℝ) else 0 := by
        intro B
        split_ifs with h
        · exact (Finset.prod_eq_one fun j _ => by simp [h j]).symm
        · push Not at h
          obtain ⟨j0, hj0⟩ := h
          exact (Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])).symm
      simp_rw [heq_prod]
      dsimp only [AK]
      rw [finDistPow_expect_prod A (fun tr => if ¬ suitable (μ x) x tr then (1 : ℝ) else 0) K]
      have hsingle_le : A.expect (fun tr => if ¬ suitable (μ x) x tr then (1 : ℝ) else 0) ≤ 5 / 6 := by
        have hadd : A.expect (fun tr => (if suitable (μ x) x tr then (1 : ℝ) else 0) +
            (if ¬ suitable (μ x) x tr then (1 : ℝ) else 0)) = 1 := by
          have : (fun tr => (if suitable (μ x) x tr then (1 : ℝ) else 0) +
              (if ¬ suitable (μ x) x tr then (1 : ℝ) else 0)) = fun _ => (1 : ℝ) := by
            funext tr; by_cases h : suitable (μ x) x tr <;> simp [h]
          rw [this, finDist_expect_const]
        rw [finDist_expect_add] at hadd
        have hgood := (hμ_spec x hx).2.2.1
        dsimp only [tGood] at hgood
        linarith
      have hsingle_nn : 0 ≤ A.expect (fun tr => if ¬ suitable (μ x) x tr then (1 : ℝ) else 0) :=
        finDist_expect_nonneg A _ fun _ _ => by split_ifs <;> norm_num
      have h56 : ((5 / 6 : ℝ) ^ 4) ≤ 1 / 2 := by
        have hw := gip21_e7_amp_witness.1
        have hcast : (2 : ℝ) * 5 ^ 4 < 6 ^ 4 := by exact_mod_cast hw
        norm_num
      have hpow2 : (1 / 2 : ℝ) ^ L ≤ 1 / (n : ℝ) := by
        rw [one_div_pow, one_div_le_one_div (by positivity) hn_pos]
        exact_mod_cast hn_le_pow
      calc (A.expect fun tr => if ¬ suitable (μ x) x tr then (1 : ℝ) else 0) ^ K
          ≤ (5 / 6 : ℝ) ^ K := pow_le_pow_left₀ hsingle_nn hsingle_le K
        _ = ((5 / 6 : ℝ) ^ 4) ^ L := by dsimp only [K]; rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ L := pow_le_pow_left₀ (by positivity) h56 L
        _ ≤ 1 / (n : ℝ) := hpow2
    -- Swap expectations (`AK` and `D`) and pick a positive-weight `B` with `Pr_D[miss(B, x)] ≤ 1/n`.
    have hswap : AK.expect (fun B => D.expect fun x =>
        if ∀ j : Fin K, ¬ suitable (μ x) x (B j) then 1 else 0) ≤ 1 / (n : ℝ) := by
      rw [finDist_expect_swap AK D]
      have hle := FinDist.expect_le_expect D
        (f := fun x => AK.expect fun B => if ∀ j : Fin K, ¬ suitable (μ x) x (B j) then 1 else 0)
        (g := fun _ => 1 / (n : ℝ)) fun e he => hmiss_AK e.2 (hsupp e he)
      rwa [finDist_expect_const] at hle
    obtain ⟨eB, heB_mem, heB_pos, hB_miss⟩ := finDist_exists_pos_le AK _ (1 / (n : ℝ)) hswap
    let B := eB.2
    -- Build deterministic fallback `fb` and pruned interleaved simulation `sim`.
    let fbFn : Assignment n → Out := fun x =>
      if hx : rel.Dom x then Classical.choose (rel.total x hx)
      else
        -- Total fallback output when outside `Dom`: reuse any witness from `D` or `rel.Dom`.
        -- Wait: `Out` could be empty if `rel.Dom` is empty? `D` has `sum_one = 1`, so `D.entries ≠ []`!
        have hexD : ∃ e ∈ D.entries, rel.Dom e.2 := by
          cases hL : D.entries with
          | nil => have h1 := D.sum_one; rw [hL] at h1; simp at h1
          | cons e0 _ => exact ⟨e0, List.mem_cons_self, hsupp e0 (hL ▸ List.mem_cons_self)⟩
        Classical.choose (rel.total (Classical.choose hexD).2 (Classical.choose_spec hexD).2)
    let fb := fullScanDT fbFn (List.finRange n) (fun _ => false)
    let ts := List.ofFn B
    let fuel := K * (n + 1) + 1
    let sim := dtPrune (emptyAssign n) (interleaveAux fb fuel ts)
    refine ⟨sim, ?_, ?_⟩
    · intro x hx
      rw [dtPrune_eval (emptyAssign n) _ x fun _ _ h => by cases h]
      have hfb_sol : rel.Rel x (fb.eval x) := by
        dsimp only [fb]; rw [fullScanDT_eval]; dsimp only [fbFn]; simp only [hx, ↓reduceDIte]
        exact Classical.choose_spec (rel.total x hx)
      refine interleaveAux_sound rel fb x hfb_sol fuel ts fun tr htr y hy => ?_
      rcases List.mem_ofFn.mp htr with ⟨j, rfl⟩
      obtain ⟨eA, heA_mem, heA_pos, heA_eq⟩ := finDistPow_mem_pos A K eB heB_mem heB_pos j
      dsimp only [B] at hy
      rw [← heA_eq] at hy
      exact (hA_sound x hx).1 eA heA_mem heA_pos y hy
    · -- Expected cost bound: `12 * L * (L + 1) * r₀ + 1`.
      have hpt_cost : ∀ e ∈ D.entries,
          (dtCost sim e.2 : ℝ) ≤
            (12 * (L : ℝ) * r₀) * (μ e.2 : ℝ) +
            (n : ℝ) * if ∀ j : Fin K, ¬ suitable (μ e.2) e.2 (B j) then 1 else 0 := by
        intro e he
        have hx := hsupp e he
        split_ifs with hmiss
        · rw [mul_one]
          have hcn : (dtCost sim e.2 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast dtPrune_empty_cost_le_n _ e.2
          have hnn : 0 ≤ (12 * (L : ℝ) * r₀) * (μ e.2 : ℝ) := by positivity
          linarith
        · rw [mul_zero, add_zero]
          push Not at hmiss
          obtain ⟨j0, hj0⟩ := hmiss
          have hsuit : suitable (μ e.2) e.2 (B j0) := by exact hj0
          -- Split `ts = List.ofFn B` around `j0`.
          have hsplit : ∃ pre suf, ts = pre ++ B j0 :: suf ∧ pre.length + 1 + suf.length = K := by
            have hmem : B j0 ∈ ts := List.mem_ofFn.mpr ⟨j0, rfl⟩
            obtain ⟨pre, suf, hts⟩ := List.append_of_mem hmem
            refine ⟨pre, suf, hts, ?_⟩
            have hlen := congrArg List.length hts
            simp only [ts, List.length_ofFn, List.length_append, List.length_cons] at hlen
            omega
          obtain ⟨pre, suf, hts_eq, hQ_eq⟩ := hsplit
          have hc_le_n : dtCost (B j0) e.2 ≤ n := by
            obtain ⟨eA, heA_mem, _, heA_eq⟩ := finDistPow_mem_pos A K eB heB_mem heB_pos j0
            dsimp only [B]; rw [← heA_eq]; exact hA_le_n eA heA_mem e.2
          have hfuel_ok : pre.length + (pre.length + 1 + suf.length) * dtCost (B j0) e.2 + 1 ≤ fuel := by
            dsimp only [fuel]; rw [hQ_eq]
            have : pre.length ≤ K := by omega
            have hmul : K * dtCost (B j0) e.2 + K ≤ K * (n + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              exact Nat.add_le_add_right (Nat.mul_le_mul_left K hc_le_n) K
            omega
          have hc_inter : dtCost sim e.2 ≤ pre.length + K * dtCost (B j0) e.2 := by
            refine (dtPrune_cost_le (emptyAssign n) _ e.2 fun _ _ h => by cases h).trans ?_
            rw [hts_eq, ← hQ_eq]
            exact interleaveAux_cost_le_exact fb e.2 fuel pre suf (B j0) hsuit.1 hfuel_ok
          have hc_real : (dtCost sim e.2 : ℝ) ≤ (K : ℝ) * ((dtCost (B j0) e.2 : ℝ) + 1) := by
            have hpre_le : pre.length ≤ K := by omega
            have hnat : dtCost sim e.2 ≤ K * (dtCost (B j0) e.2 + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            exact_mod_cast hnat
          have hμ1 : (1 : ℝ) ≤ (μ e.2 : ℝ) := by exact_mod_cast (hμ_spec e.2 hx).1
          have hK_r : (K : ℝ) = 4 * (L : ℝ) := by dsimp only [K]; push_cast; rfl
          have h1_le : (1 : ℝ) ≤ (μ e.2 : ℝ) * r₀ := by nlinarith
          have hcost_j0 : (dtCost (B j0) e.2 : ℝ) ≤ 2 * (μ e.2 : ℝ) * r₀ := hsuit.2
          have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
          nlinarith
      -- Bound `D.expect μ ≤ L + 1` via exact dyadic summation (`[GIP21-E7]`).
      have hμ_exp : D.expect (fun x => (μ x : ℝ)) ≤ (L : ℝ) + 1 := by
        have hpt_μ : ∀ e ∈ D.entries,
            (μ e.2 : ℝ) ≤ 1 + ∑ i ∈ Finset.range L,
              ((2 ^ i : Nat) : ℝ) * if 2 ^ i < μ e.2 then 1 else 0 := by
          intro e he
          have hx := hsupp e he
          have hdy := nat_le_one_add_dyadic_sum L (μ e.2) (hμ_spec e.2 hx).1
            ((hμ_spec e.2 hx).2.1.trans hn_le_pow)
          have hcast : (μ e.2 : ℝ) ≤ 1 + ∑ i ∈ Finset.range L,
              ((if 2 ^ i < μ e.2 then 2 ^ i else 0 : Nat) : ℝ) := by
            exact_mod_cast hdy
          refine hcast.trans (le_of_eq ?_)
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        have hle := FinDist.expect_le_expect D
          (f := fun x => (μ x : ℝ))
          (g := fun x => 1 + ∑ i ∈ Finset.range L, ((2 ^ i : Nat) : ℝ) * if 2 ^ i < μ x then 1 else 0)
          hpt_μ
        rw [finDist_expect_add, finDist_expect_const, finDist_expect_finset_sum] at hle
        have hterm : ∀ i ∈ Finset.range L,
            D.expect (fun x => ((2 ^ i : Nat) : ℝ) * if 2 ^ i < μ x then 1 else 0) ≤ 1 := by
          intro i _
          rw [FinDist.expect_const_mul]
          have h2pos : (0 : ℝ) < ((2 ^ i : Nat) : ℝ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
          have hprob : D.expect (fun x => if 2 ^ i < μ x then (1 : ℝ) else 0) ≤
              1 / ((2 ^ i : Nat) : ℝ) := by
            refine (FinDist.expect_le_expect D (g := fun x => if ¬ tGood (2 ^ i) x then 1 else 0)
              fun e he => ?_).trans (hnot_good_prob (2 ^ i) (Nat.one_le_two_pow))
            by_cases hlt : 2 ^ i < μ e.2
            · have hng : ¬ tGood (2 ^ i) e.2 := (hμ_spec e.2 (hsupp e he)).2.2.2 (2 ^ i) Nat.one_le_two_pow hlt
              simp [hlt, hng]
            · simp [hlt]; split_ifs <;> norm_num
          calc ((2 ^ i : Nat) : ℝ) * D.expect (fun x => if 2 ^ i < μ x then 1 else 0)
              ≤ ((2 ^ i : Nat) : ℝ) * (1 / ((2 ^ i : Nat) : ℝ)) :=
                mul_le_mul_of_nonneg_left hprob (le_of_lt h2pos)
            _ = 1 := by field_simp [ne_of_gt h2pos]
        have hsum_L : ∑ i ∈ Finset.range L,
            D.expect (fun x => ((2 ^ i : Nat) : ℝ) * if 2 ^ i < μ x then 1 else 0) ≤ (L : ℝ) := by
          calc _ ≤ ∑ _i ∈ Finset.range L, (1 : ℝ) := Finset.sum_le_sum hterm
            _ = (L : ℝ) := by simp
        linarith
      dsimp only [avgDetCost]
      have htot := FinDist.expect_le_expect D
        (f := fun x => (dtCost sim x : ℝ))
        (g := fun x => (12 * (L : ℝ) * r₀) * (μ x : ℝ) +
          (n : ℝ) * if ∀ j : Fin K, ¬ suitable (μ x) x (B j) then 1 else 0)
        hpt_cost
      rw [finDist_expect_add, FinDist.expect_const_mul, FinDist.expect_const_mul] at htot
      have htail : (n : ℝ) * D.expect (fun x => if ∀ j : Fin K, ¬ suitable (μ x) x (B j) then 1 else 0) ≤ 1 := by
        calc _ ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hB_miss (le_of_lt hn_pos)
          _ = 1 := by field_simp [ne_of_gt hn_pos]
      have h12nn : (0 : ℝ) ≤ 12 * (L : ℝ) * r₀ := by positivity
      have hmain : (12 * (L : ℝ) * r₀) * D.expect (fun x => (μ x : ℝ)) ≤
          12 * (L : ℝ) * ((L : ℝ) + 1) * r₀ := by
        have := mul_le_mul_of_nonneg_left hμ_exp h12nn
        linarith
      dsimp only [L, r₀] at hmain htot htail
      linarith

/-- Elementary hyperbolic-cosine bound `cosh t ≤ exp (t^2 / 2)` for Hoeffding's inequality. -/
theorem cosh_le_exp_half_sq (t : ℝ) : (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → (Real.exp s + Real.exp (-s)) / 2 ≤ Real.exp (s ^ 2 / 2) := by
    intro s hs
    -- Step 1: `k(u) = (1 + u) - (1 - u) * exp (2 * u)` has `k(0) = 0` and `k'(u) ≥ 0` on `[0, ∞)`.
    have hk_deriv := fun u : ℝ =>
      ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).sub
        (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul
          ((Real.hasDerivAt_exp (2 * id u)).comp u ((hasDerivAt_id u).const_mul (2 : ℝ))))
    have hk_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ (1 + u) - (1 - u) * Real.exp (2 * u) := by
      intro u hu
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (fun x _ => (hk_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hk_deriv x).differentiableAt.differentiableWithinAt)
        (fun x _ => by
          rw [(hk_deriv x).deriv]
          simp only [Pi.sub_apply, Function.comp_apply, id_eq]
          have hexp : 1 - 2 * x ≤ Real.exp (-2 * x) := by
            have := Real.add_one_le_exp (-2 * x); linarith
          have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt (Real.exp_pos (2 * x)))
          rw [← Real.exp_add] at hmul
          have hzero : -2 * x + 2 * x = 0 := by ring
          rw [hzero, Real.exp_zero] at hmul
          linarith)
      have hstep := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq,
        mul_zero, Real.exp_zero] at hstep
      linarith
    -- Step 2: `h(u) = exp (-u^2/2) * (exp u + exp (-u))` has `h(0) = 2` and `h'(u) ≤ 0` on `[0, ∞)`.
    have hh_deriv := fun u : ℝ =>
      ((Real.hasDerivAt_exp (-(u ^ 2 / 2))).comp u (((hasDerivAt_pow 2 u).div_const 2).neg)).mul
        ((Real.hasDerivAt_exp u).add ((Real.hasDerivAt_exp (-id u)).comp u (hasDerivAt_id u).neg))
    have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        rw [(hh_deriv x).deriv]
        simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply, id_eq, Nat.cast_ofNat]
        have hk := hk_nonneg x hx0
        have hval : Real.exp (-(x ^ 2 / 2)) * -(2 * x ^ (2 - 1) / 2) * (Real.exp x + Real.exp (-x)) +
            Real.exp (-(x ^ 2 / 2)) * (Real.exp x + Real.exp (-x) * -1) =
            Real.exp (-(x ^ 2 / 2)) * ((1 - x) * Real.exp x - (1 + x) * Real.exp (-x)) := by ring
        rw [hval]
        have hmul : (1 - x) * Real.exp x - (1 + x) * Real.exp (-x) ≤ 0 := by
          have hpos : 0 < Real.exp x := Real.exp_pos x
          have hprod : ((1 - x) * Real.exp x - (1 + x) * Real.exp (-x)) * Real.exp x ≤ 0 := by
            have halg : ((1 - x) * Real.exp x - (1 + x) * Real.exp (-x)) * Real.exp x =
                (1 - x) * Real.exp (2 * x) - (1 + x) := by
              rw [sub_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
              have h2x : x + x = 2 * x := by ring
              have h0x : -x + x = 0 := by ring
              rw [h2x, h0x, Real.exp_zero, mul_one]
            rw [halg]; linarith
          exact nonpos_of_mul_nonpos_left hprod hpos
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hmul)
    have hle2 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Function.comp_apply] at hle2
    have h0 : Real.exp (-(0 ^ 2 / 2)) * (Real.exp 0 + Real.exp (-0)) = 2 := by norm_num
    rw [h0] at hle2
    have hpos : 0 < Real.exp (s ^ 2 / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hle2 (le_of_lt hpos)
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have hcancel : s ^ 2 / 2 + -(s ^ 2 / 2) = 0 := by ring
    rw [hcancel, Real.exp_zero, one_mul] at hmul
    linarith
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have := hnonneg (-t) (by linarith)
    simpa [neg_sq, add_comm] using this

/-- Elementary Hoeffding bound for sampling `q` independent coordinates of `x : Assignment n`
with replacement: for any `δ > 0`,
`#{B : Fin q → Fin n | |empAvg x B - d(x)| > δ} ≤ 2 * exp (-q * δ^2 / 2) * n ^ q`. -/
theorem hoeffding_sample_count_le {n q : Nat} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (x : Assignment n) {δ : ℝ} (hδ : 0 < δ) :
    let d : ℝ := (hammingWt x : ℝ) / (n : ℝ)
    let empAvg : (Fin q → Fin n) → ℝ := fun B =>
      (∑ a : Fin q, if x (B a) then (1 : ℝ) else 0) / (q : ℝ)
    ((Finset.univ.filter fun B : Fin q → Fin n => δ < |empAvg B - d|).card : ℝ) ≤
      2 * Real.exp (-(q : ℝ) * δ ^ 2 / 2) * (n : ℝ) ^ q := by
  classical
  intro d empAvg
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hd_bounds : 0 ≤ d ∧ d ≤ 1 := by
    dsimp only [d]
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos), (div_le_one hn_pos).mpr ?_⟩
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  -- Single-bit centered MGF: for any `s : ℝ`, `∑ i : Fin n, exp (s * (bit i - d)) ≤ n * exp (s^2 / 2)`.
  have hmgf_one : ∀ s : ℝ,
      (∑ i : Fin n, Real.exp (s * ((if x i then (1 : ℝ) else 0) - d))) ≤
        (n : ℝ) * Real.exp (s ^ 2 / 2) := by
    intro s
    have hpt : ∀ i : Fin n,
        Real.exp (s * ((if x i then (1 : ℝ) else 0) - d)) ≤
          ((1 + ((if x i then (1 : ℝ) else 0) - d)) / 2) * Real.exp s +
          ((1 - ((if x i then (1 : ℝ) else 0) - d)) / 2) * Real.exp (-s) := by
      intro i
      let y : ℝ := (if x i then (1 : ℝ) else 0) - d
      have hy_lo : -1 ≤ y := by dsimp only [y]; split_ifs <;> linarith [hd_bounds.1, hd_bounds.2]
      have hy_hi : y ≤ 1 := by dsimp only [y]; split_ifs <;> linarith [hd_bounds.1, hd_bounds.2]
      have ha_nn : 0 ≤ (1 + y) / 2 := by linarith
      have hb_nn : 0 ≤ (1 - y) / 2 := by linarith
      have hab : (1 + y) / 2 + (1 - y) / 2 = 1 := by ring
      have hconv := convexOn_exp.2 (Set.mem_univ s) (Set.mem_univ (-s)) ha_nn hb_nn hab
      dsimp only [smul_eq_mul] at hconv
      have harg : (1 + y) / 2 * s + (1 - y) / 2 * -s = s * y := by ring
      rwa [harg] at hconv
    have hsum_y : ∑ i : Fin n, ((if x i then (1 : ℝ) else 0) - d) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [d, hammingWt]
      field_simp [ne_of_gt hn_pos]
      ring
    calc ∑ i : Fin n, Real.exp (s * ((if x i then (1 : ℝ) else 0) - d))
        ≤ ∑ i : Fin n, (((1 + ((if x i then (1 : ℝ) else 0) - d)) / 2) * Real.exp s +
            ((1 - ((if x i then (1 : ℝ) else 0) - d)) / 2) * Real.exp (-s)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (n : ℝ) * ((Real.exp s + Real.exp (-s)) / 2) := by
          have hrew : ∀ i : Fin n,
              (((1 + ((if x i then (1 : ℝ) else 0) - d)) / 2) * Real.exp s +
                ((1 - ((if x i then (1 : ℝ) else 0) - d)) / 2) * Real.exp (-s)) =
              ((Real.exp s + Real.exp (-s)) / 2) +
                ((Real.exp s - Real.exp (-s)) / 2) * ((if x i then (1 : ℝ) else 0) - d) := by
            intro i; ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_y, mul_zero, add_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.exp (s ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq s) (le_of_lt hn_pos)
  -- One-sided Chernoff for signed `s ∈ {δ, -δ}`.
  have honeside : ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
      ((Finset.univ.filter fun B : Fin q → Fin n => δ < sign * (empAvg B - d)).card : ℝ) ≤
        Real.exp (-(q : ℝ) * δ ^ 2 / 2) * (n : ℝ) ^ q := by
    intro sign hsign
    let s := sign * δ
    have hs_sq : s ^ 2 = δ ^ 2 := by rcases hsign with rfl | rfl <;> dsimp only [s] <;> ring
    have hmarkov : Real.exp ((q : ℝ) * δ ^ 2) *
        ((Finset.univ.filter fun B : Fin q → Fin n => δ < sign * (empAvg B - d)).card : ℝ) ≤
        ∑ B : Fin q → Fin n, ∏ a : Fin q,
          Real.exp (s * ((if x (B a) then (1 : ℝ) else 0) - d)) := by
      calc Real.exp ((q : ℝ) * δ ^ 2) * _
          = ∑ _B ∈ Finset.univ.filter (fun B : Fin q → Fin n => δ < sign * (empAvg B - d)),
              Real.exp ((q : ℝ) * δ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ B ∈ Finset.univ.filter (fun B : Fin q → Fin n => δ < sign * (empAvg B - d)),
              ∏ a : Fin q, Real.exp (s * ((if x (B a) then (1 : ℝ) else 0) - d)) := by
            refine Finset.sum_le_sum fun B hB => ?_
            have hgt := (Finset.mem_filter.mp hB).2
            rw [← Real.exp_sum]
            refine Real.exp_le_exp.mpr ?_
            have hsum_eq : ∑ a : Fin q, s * ((if x (B a) then (1 : ℝ) else 0) - d) =
                (q : ℝ) * δ * (sign * (empAvg B - d)) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              dsimp only [empAvg, s]
              field_simp [ne_of_gt hq_pos]
            rw [hsum_eq]
            have hqd : 0 < (q : ℝ) * δ := mul_pos hq_pos hδ
            nlinarith
        _ ≤ ∑ B : Fin q → Fin n, ∏ a : Fin q,
              Real.exp (s * ((if x (B a) then (1 : ℝ) else 0) - d)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
    have hprod_sum : (∑ B : Fin q → Fin n, ∏ a : Fin q,
        Real.exp (s * ((if x (B a) then (1 : ℝ) else 0) - d))) =
        (∑ i : Fin n, Real.exp (s * ((if x i then (1 : ℝ) else 0) - d))) ^ q := by
      rw [← Fintype.prod_sum (fun (_ : Fin q) (i : Fin n) =>
        Real.exp (s * ((if x i then (1 : ℝ) else 0) - d))),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbound : Real.exp ((q : ℝ) * δ ^ 2) *
        ((Finset.univ.filter fun B : Fin q → Fin n => δ < sign * (empAvg B - d)).card : ℝ) ≤
        ((n : ℝ) * Real.exp (s ^ 2 / 2)) ^ q := by
      refine hmarkov.trans ?_
      rw [hprod_sum]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) (hmgf_one s) q
    rw [mul_pow, ← Real.exp_nat_mul, hs_sq] at hbound
    have hpos := Real.exp_pos ((q : ℝ) * δ ^ 2)
    have hrew : Real.exp ((q : ℝ) * (δ ^ 2 / 2)) =
        Real.exp ((q : ℝ) * δ ^ 2) * Real.exp (-(q : ℝ) * δ ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrew] at hbound
    have hmul2 : Real.exp ((q : ℝ) * δ ^ 2) *
        ((Finset.univ.filter fun B : Fin q → Fin n => δ < sign * (empAvg B - d)).card : ℝ) ≤
        Real.exp ((q : ℝ) * δ ^ 2) * (Real.exp (-(q : ℝ) * δ ^ 2 / 2) * (n : ℝ) ^ q) := by
      linarith
    exact le_of_mul_le_mul_left hmul2 hpos
  have hcover : (Finset.univ.filter fun B : Fin q → Fin n => δ < |empAvg B - d|) ⊆
      (Finset.univ.filter fun B : Fin q → Fin n => δ < 1 * (empAvg B - d)) ∪
      (Finset.univ.filter fun B : Fin q → Fin n => δ < (-1) * (empAvg B - d)) := by
    intro B hB
    have hlt := (Finset.mem_filter.mp hB).2
    rcases lt_abs.mp hlt with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hcard_le : ((Finset.univ.filter fun B : Fin q → Fin n => δ < |empAvg B - d|).card : ℝ) ≤
      ((Finset.univ.filter fun B : Fin q → Fin n => δ < 1 * (empAvg B - d)).card : ℝ) +
      ((Finset.univ.filter fun B : Fin q → Fin n => δ < (-1) * (empAvg B - d)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have h1 := honeside 1 (Or.inl rfl)
  have h2 := honeside (-1) (Or.inr rfl)
  linarith

/-- `ε`-Hamming-Weight Estimation (`ε`-HWE) over `ℚ`: on any `n`-bit string `x`, output a rational
`y : ℚ` within additive error `ε` of `hammingWt x / n`. -/
def hweRel (n : Nat) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 ≤ ε) : PromiseSearchRel n ℚ :=
  PromiseSearchRel.ofTotal
    (fun x y => |(y : ℝ) - (hammingWt x : ℝ) / (n : ℝ)| ≤ ε)
    (fun x => ⟨((hammingWt x : ℚ) / (n : ℚ)), by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp [hε]⟩)

/-- Helper decision tree querying a list `L : List (Fin n)` of coordinates and passing the empirical
count of `1`s to continuation `k`. -/
def countQueriesDT {n : Nat} {Out : Type} :
    List (Fin n) → Nat → (Nat → QueryDT (Fin n) Bool Out) → QueryDT (Fin n) Bool Out
  | [], acc, k => k acc
  | i :: rest, acc, k =>
      .branch i fun b => countQueriesDT rest (if b then acc + 1 else acc) k

/-- Evaluation and cost of `countQueriesDT`. -/
theorem countQueriesDT_spec {n : Nat} {Out : Type} (L : List (Fin n)) (acc : Nat)
    (k : Nat → QueryDT (Fin n) Bool Out) (x : Assignment n) :
    (countQueriesDT L acc k).eval x = (k (acc + (L.filter fun i => x i).length)).eval x ∧
    dtCost (countQueriesDT L acc k) x =
      L.length + dtCost (k (acc + (L.filter fun i => x i).length)) x := by
  induction L generalizing acc with
  | nil => simp [countQueriesDT]
  | cons i rest ih =>
      simp only [countQueriesDT, QueryDT.eval, dtCost, List.filter_cons, List.length_cons]
      cases hxi : x i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ih acc
        exact ⟨h1, by omega⟩
      · simp only [↓reduceIte, List.length_cons]
        obtain ⟨h1, h2⟩ := ih (acc + 1)
        have hadd : acc + 1 + (rest.filter fun j => x j).length =
            acc + ((rest.filter fun j => x j).length + 1) := by omega
        rw [hadd] at h1 h2
        exact ⟨h1, by omega⟩

/-- Depth of `countQueriesDT L acc (fun c => .leaf (g c))` is at most `L.length`. -/
theorem countQueriesDT_leaf_depth_le {n : Nat} {Out : Type} (L : List (Fin n)) (acc : Nat)
    (g : Nat → Out) : dtDepth (countQueriesDT L acc fun c => .leaf (g c)) ≤ L.length := by
  induction L generalizing acc with
  | nil => simp [countQueriesDT, dtDepth]
  | cons i rest ih =>
      dsimp only [countQueriesDT, dtDepth, List.length_cons]
      have h0 := ih acc
      have h1 := ih (acc + 1)
      have hmax : max (dtDepth (countQueriesDT rest (if false then acc + 1 else acc) fun c => .leaf (g c)))
          (dtDepth (countQueriesDT rest (if true then acc + 1 else acc) fun c => .leaf (g c))) ≤ rest.length := by
        simpa using max_le h0 h1
      omega

/-- Lightweight metric space structure on an output type `O` for GIP '21 Theorems 27–28. -/
structure MetricDist (O : Type) where
  dist : O → O → ℝ
  nonneg : ∀ x y, 0 ≤ dist x y
  self : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- Metric `ε`-approximation search relation for `f : Assignment n → O` over domain `Dom`. -/
def metricApproxRel {n : Nat} {O : Type} (M : MetricDist O) (Dom : Assignment n → Prop)
    (f : Assignment n → O) (ε : ℝ) (hε : 0 ≤ ε) : PromiseSearchRel n O where
  Dom := Dom
  Rel := fun x y => M.dist y (f x) ≤ ε
  total := fun x _ => ⟨f x, by rw [M.self]; exact hε⟩

/-- **Shared GIP '21 Section 6 Average-Case Pseudodeterministic Reduction:**
Given ANY depth-`≤ d` randomized algorithm `Ramp : RandDT n O` achieving `M.dist (t.eval x) (f x) ≤ ε / 4`
with failure probability `≤ 1 / (5 * n)` on every `x ∈ Dom`, for every distribution `D` supported
on `Dom`, `metricApproxRel M Dom f ε` is solvable on average over `D` by a `1/5`-error (hence
`1/3`-error) pseudodeterministic algorithm with expected query complexity `≤ 2 * d + 2 / 5`. -/
theorem metric_avg_pseudodet_of_amp_sampler {n d : Nat} {O : Type} (hn : 1 ≤ n)
    (M : MetricDist O) (Dom : Assignment n → Prop) (f : Assignment n → O)
    {ε : ℝ} (hε : 0 < ε) (Ramp : RandDT n O) (hRamp_depth : Ramp.depth ≤ d)
    (hRamp_err : ∀ x, Dom x →
      Ramp.expect (fun t => if ε / 4 < M.dist (t.eval x) (f x) then 1 else 0) ≤ 1 / (5 * (n : ℝ)))
    (D : FinDist (Assignment n)) (hsupp : SupportedOn D Dom) :
    AvgBoundedPseudodetSolvable (metricApproxRel M Dom f ε (le_of_lt hε)) D (2 * (d : ℝ) + 2 / 5) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Step 1: Averaging over `Ramp` picks a fixed `tA` with `Pr_D[dist(tA(x), f(x)) > ε/4] ≤ 1/(5n)`.
  have hswap : Ramp.expect (fun tA => D.expect fun x =>
      if ε / 4 < M.dist (tA.eval x) (f x) then 1 else 0) ≤ 1 / (5 * (n : ℝ)) := by
    rw [finDist_expect_swap Ramp D]
    have hle := FinDist.expect_le_expect D
      (f := fun x => Ramp.expect fun tA => if ε / 4 < M.dist (tA.eval x) (f x) then 1 else 0)
      (g := fun _ => 1 / (5 * (n : ℝ))) fun e he =>
      hRamp_err e.2 (hsupp e he)
    rwa [finDist_expect_const] at hle
  obtain ⟨eA, heA_mem, _, htA_err⟩ := finDist_exists_pos_le Ramp _ (1 / (5 * (n : ℝ))) hswap
  let tA := eA.2
  have htA_depth : dtDepth tA ≤ d := (Ramp.dtDepth_le_depth eA heA_mem).trans hRamp_depth
  -- Step 2: Canonical `pCanon x` (`tA.eval x` if `Pr_{tB}[dist(tB, tA) ≤ ε/2] > 1/5`, else `f x`).
  let closeProb (x : Assignment n) : ℝ :=
    Ramp.expect fun tB => if M.dist (tB.eval x) (tA.eval x) ≤ ε / 2 then 1 else 0
  let pCanon (x : Assignment n) : O := if 1 / 5 < closeProb x then tA.eval x else f x
  have hp_valid : ∀ x, Dom x → M.dist (pCanon x) (f x) ≤ ε := by
    intro x hx
    dsimp only [pCanon]
    by_cases hc : 1 / 5 < closeProb x
    · simp only [hc, ↓reduceIte]
      have hbad := hRamp_err x hx
      have hgood : (4 / 5 : ℝ) ≤ Ramp.expect fun tB =>
          if M.dist (tB.eval x) (f x) ≤ ε / 4 then 1 else 0 := by
        have hadd : Ramp.expect (fun tB =>
            (if M.dist (tB.eval x) (f x) ≤ ε / 4 then (1 : ℝ) else 0) +
            (if ε / 4 < M.dist (tB.eval x) (f x) then 1 else 0)) = 1 := by
          have : (fun tB : QueryDT (Fin n) Bool O =>
              (if M.dist (tB.eval x) (f x) ≤ ε / 4 then (1 : ℝ) else 0) +
              (if ε / 4 < M.dist (tB.eval x) (f x) then 1 else 0)) = fun _ => (1 : ℝ) := by
            funext tB
            by_cases h : M.dist (tB.eval x) (f x) ≤ ε / 4
            · simp [h, not_lt_of_ge h]
            · simp [h, lt_of_not_ge h]
          rw [this, finDist_expect_const]
        rw [finDist_expect_add] at hadd
        have h5n : 1 / (5 * (n : ℝ)) ≤ 1 / 5 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        linarith
      have hsum_gt : (1 : ℝ) < Ramp.expect fun tB =>
          (if M.dist (tB.eval x) (f x) ≤ ε / 4 then (1 : ℝ) else 0) +
          (if M.dist (tB.eval x) (tA.eval x) ≤ ε / 2 then 1 else 0) := by
        rw [finDist_expect_add]; linarith
      have hex_both : ∃ tB : QueryDT (Fin n) Bool O,
          M.dist (tB.eval x) (f x) ≤ ε / 4 ∧ M.dist (tB.eval x) (tA.eval x) ≤ ε / 2 := by
        by_contra hall
        push Not at hall
        have hpt : ∀ e ∈ Ramp.entries,
            (if M.dist (e.2.eval x) (f x) ≤ ε / 4 then (1 : ℝ) else 0) +
            (if M.dist (e.2.eval x) (tA.eval x) ≤ ε / 2 then 1 else 0) ≤ 1 := by
          intro e _
          by_cases h1 : M.dist (e.2.eval x) (f x) ≤ ε / 4
          · simp [h1, not_le.mpr (hall e.2 h1)]
          · simp [h1]; split_ifs <;> norm_num
        have hle1 := FinDist.expect_le_expect Ramp
          (f := fun tB => (if M.dist (tB.eval x) (f x) ≤ ε / 4 then (1 : ℝ) else 0) +
            (if M.dist (tB.eval x) (tA.eval x) ≤ ε / 2 then 1 else 0))
          (g := fun _ => (1 : ℝ)) hpt
        rw [finDist_expect_const] at hle1
        linarith
      obtain ⟨tB, h1, h2⟩ := hex_both
      have htri := M.triangle (tA.eval x) (tB.eval x) (f x)
      rw [M.symm (tA.eval x) (tB.eval x)] at htri
      linarith
    · simp only [hc, ↓reduceIte, M.self]; exact le_of_lt hε
  -- Step 3: Build pseudodeterministic algorithm `Alg` running `tA`, `tB ~ Ramp`, and pruned fallback.
  let mkAlgTree (tB : QueryDT (Fin n) Bool O) : QueryDT (Fin n) Bool O :=
    dtPrune (emptyAssign n)
      (dtBind tA fun yA =>
        dtBind tB fun yB =>
          if M.dist yB yA ≤ ε / 2 then .leaf yA
          else fullScanDT pCanon (List.finRange n) (fun _ => false))
  have hmk_eval : ∀ tB x, (mkAlgTree tB).eval x =
      if M.dist (tB.eval x) (tA.eval x) ≤ ε / 2 then tA.eval x else pCanon x := by
    intro tB x
    dsimp only [mkAlgTree]
    rw [dtPrune_eval (emptyAssign n) _ x (fun _ _ h => by cases h), dtBind_eval, dtBind_eval]
    by_cases hd : M.dist (tB.eval x) (tA.eval x) ≤ ε / 2
    · simp only [hd, ↓reduceIte, QueryDT.eval]
    · simp only [hd, ↓reduceIte, fullScanDT_eval]
  have hmk_cost_close : ∀ tB x, dtDepth tB ≤ d →
      M.dist (tB.eval x) (tA.eval x) ≤ ε / 2 → dtCost (mkAlgTree tB) x ≤ 2 * d := by
    intro tB x hdB hc
    dsimp only [mkAlgTree]
    refine (dtPrune_cost_le (emptyAssign n) _ x fun _ _ h => by cases h).trans ?_
    have hbind_cost : ∀ {O₁ O₂ : Type} (u : QueryDT (Fin n) Bool O₁)
        (cont : O₁ → QueryDT (Fin n) Bool O₂),
        dtCost (dtBind u cont) x = dtCost u x + dtCost (cont (u.eval x)) x := by
      intro _ _ u cont
      induction u with
      | leaf _ => simp [dtBind, dtCost, QueryDT.eval]
      | branch v c ih => simp [dtBind, dtCost, QueryDT.eval, ih]; omega
    rw [hbind_cost, hbind_cost]
    simp only [hc, ↓reduceIte, dtCost, add_zero]
    have h1 := (dtCost_le_dtDepth tA x).trans htA_depth
    have h2 := (dtCost_le_dtDepth tB x).trans hdB
    omega
  let Alg : RandDT n O := Ramp.map mkAlgTree
  refine ⟨pCanon, Alg, hp_valid, ?_, ?_⟩
  · intro x _
    dsimp only [RandDT.fnErrProb, Alg]
    rw [FinDist.expect_map]
    by_cases hc : 1 / 5 < closeProb x
    · have h0 : ∀ e ∈ Ramp.entries,
          (if (mkAlgTree e.2).eval x = pCanon x then (0 : ℝ) else 1) ≤ 0 := by
        intro e _
        rw [hmk_eval]
        have hp_eq : pCanon x = tA.eval x := by dsimp only [pCanon]; simp only [hc, ↓reduceIte]
        rw [hp_eq]
        by_cases hd : M.dist (e.2.eval x) (tA.eval x) ≤ ε / 2 <;> simp [hd]
      have hle := FinDist.expect_le_expect Ramp
        (f := fun tB => if (mkAlgTree tB).eval x = pCanon x then (0 : ℝ) else 1)
        (g := fun _ => (0 : ℝ)) h0
      rw [finDist_expect_const] at hle
      linarith
    · have hle : Ramp.expect (fun tB => if (mkAlgTree tB).eval x = pCanon x then (0 : ℝ) else 1) ≤
          closeProb x := by
        refine FinDist.expect_le_expect Ramp fun e _ => ?_
        rw [hmk_eval]
        by_cases hd : M.dist (e.2.eval x) (tA.eval x) ≤ ε / 2
        · simp only [hd, ↓reduceIte]; split_ifs <;> norm_num
        · simp [hd]
      have hc' : closeProb x ≤ 1 / 5 := le_of_not_gt hc
      linarith
  · dsimp only [avgRandCost, Alg]
    have hpt_x : ∀ e ∈ D.entries,
        (Ramp.map mkAlgTree).expect (fun t => (dtCost t e.2 : ℝ)) ≤
          2 * (d : ℝ) +
          (n : ℝ) * (if ε / 4 < M.dist (tA.eval e.2) (f e.2) then 1 else 0) + 1 / 5 := by
      intro e he
      rw [FinDist.expect_map]
      have hptB : ∀ eB ∈ Ramp.entries,
          (dtCost (mkAlgTree eB.2) e.2 : ℝ) ≤
            (2 * (d : ℝ) + (n : ℝ) * if ε / 4 < M.dist (tA.eval e.2) (f e.2) then 1 else 0) +
            (n : ℝ) * if ε / 4 < M.dist (eB.2.eval e.2) (f e.2) then 1 else 0 := by
        intro eB heB
        by_cases hA : ε / 4 < M.dist (tA.eval e.2) (f e.2)
        · simp only [hA, ↓reduceIte, mul_one]
          have hcn : (dtCost (mkAlgTree eB.2) e.2 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast dtPrune_empty_cost_le_n _ e.2
          have hnn1 : 0 ≤ 2 * (d : ℝ) := by positivity
          have hnn2 : 0 ≤ (n : ℝ) * if ε / 4 < M.dist (eB.2.eval e.2) (f e.2) then 1 else 0 := by
            split_ifs <;> positivity
          linarith
        · by_cases hB : ε / 4 < M.dist (eB.2.eval e.2) (f e.2)
          · simp only [hA, hB, ↓reduceIte, mul_zero, add_zero, mul_one]
            have hcn : (dtCost (mkAlgTree eB.2) e.2 : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast dtPrune_empty_cost_le_n _ e.2
            have hnn1 : 0 ≤ 2 * (d : ℝ) := by positivity
            linarith
          · simp only [hA, hB, ↓reduceIte, mul_zero, add_zero]
            have hA' : M.dist (tA.eval e.2) (f e.2) ≤ ε / 4 := le_of_not_gt hA
            have hB' : M.dist (eB.2.eval e.2) (f e.2) ≤ ε / 4 := le_of_not_gt hB
            have htri := M.triangle (eB.2.eval e.2) (f e.2) (tA.eval e.2)
            rw [M.symm (f e.2) (tA.eval e.2)] at htri
            have hc := hmk_cost_close eB.2 e.2 ((Ramp.dtDepth_le_depth eB heB).trans hRamp_depth) (by linarith)
            have hcast : (dtCost (mkAlgTree eB.2) e.2 : ℝ) ≤ ((2 * d : Nat) : ℝ) := by exact_mod_cast hc
            push_cast at hcast; exact hcast
      have hleB := FinDist.expect_le_expect Ramp
        (f := fun tB => (dtCost (mkAlgTree tB) e.2 : ℝ))
        (g := fun tB => (2 * (d : ℝ) + (n : ℝ) * if ε / 4 < M.dist (tA.eval e.2) (f e.2) then 1 else 0) +
          (n : ℝ) * if ε / 4 < M.dist (tB.eval e.2) (f e.2) then 1 else 0) hptB
      rw [finDist_expect_add, finDist_expect_const, FinDist.expect_const_mul] at hleB
      have htailB : (n : ℝ) * Ramp.expect (fun tB =>
          if ε / 4 < M.dist (tB.eval e.2) (f e.2) then 1 else 0) ≤ 1 / 5 := by
        calc _ ≤ (n : ℝ) * (1 / (5 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (hRamp_err e.2 (hsupp e he)) (le_of_lt hn_pos)
          _ = 1 / 5 := by field_simp [ne_of_gt hn_pos]
      linarith
    have hle := FinDist.expect_le_expect D
      (f := fun x => (Ramp.map mkAlgTree).expect fun t => (dtCost t x : ℝ))
      (g := fun x => 2 * (d : ℝ) +
        (n : ℝ) * (if ε / 4 < M.dist (tA.eval x) (f x) then 1 else 0) + 1 / 5) hpt_x
    rw [finDist_expect_add, finDist_expect_add, finDist_expect_const, finDist_expect_const,
      FinDist.expect_const_mul] at hle
    have htailA : (n : ℝ) * D.expect (fun x =>
        if ε / 4 < M.dist (tA.eval x) (f x) then 1 else 0) ≤ 1 / 5 := by
      calc _ ≤ (n : ℝ) * (1 / (5 * (n : ℝ))) := mul_le_mul_of_nonneg_left htA_err (le_of_lt hn_pos)
        _ = 1 / 5 := by field_simp [ne_of_gt hn_pos]
    linarith

/-- **GIP '21 Theorem 27 (`ε`-HWE Average-Case Bounded-Error Pseudodeterministic Complexity
`O(log(n) / ε^2)`):**
For every `n ≥ 1`, every `ε > 0`, and every distribution `D` over `{0, 1}^n`, setting
`q := Nat.ceil ((32 / ε ^ 2) * Real.log (10 * n)) + 1`, `hweRel n hn ε` is solvable on average
over `D` by a `1/5`-error (hence `1/3`-error) pseudodeterministic algorithm with expected query
complexity at most `2 * q + 2 / 5 = O(log(n) / ε^2)`. -/
theorem theorem27_hwe_avg_pseudodet {n : Nat} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (D : FinDist (Assignment n)) :
    let q := Nat.ceil ((32 / ε ^ 2) * Real.log (10 * (n : ℝ))) + 1
    AvgBoundedPseudodetSolvable (hweRel n hn ε (le_of_lt hε)) D (2 * (q : ℝ) + 2 / 5) := by
  classical
  intro q
  have hq1 : 1 ≤ q := by dsimp only [q]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnq_pos : (0 : ℝ) < (n : ℝ) ^ q := pow_pos hn_pos q
  have hq_big : (32 / ε ^ 2) * Real.log (10 * (n : ℝ)) < (q : ℝ) := by
    have h1 := Nat.le_ceil ((32 / ε ^ 2) * Real.log (10 * (n : ℝ)))
    dsimp only [q]; push_cast; linarith
  have htail : 2 * Real.exp (-(q : ℝ) * (ε / 4) ^ 2 / 2) ≤ 1 / (5 * (n : ℝ)) := by
    have h10n_pos : (0 : ℝ) < 10 * (n : ℝ) := by linarith
    have hexp_le : Real.exp (-(q : ℝ) * (ε / 4) ^ 2 / 2) ≤ Real.exp (-Real.log (10 * (n : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hrew : -(q : ℝ) * (ε / 4) ^ 2 / 2 = -(q : ℝ) * (ε ^ 2 / 32) := by ring
      rw [hrew]
      have hmul : (32 / ε ^ 2) * Real.log (10 * (n : ℝ)) * (ε ^ 2 / 32) = Real.log (10 * (n : ℝ)) := by
        field_simp [ne_of_gt hε]
      have := mul_lt_mul_of_pos_right hq_big (show 0 < ε ^ 2 / 32 by positivity)
      linarith
    rw [Real.exp_neg, Real.exp_log h10n_pos] at hexp_le
    calc 2 * Real.exp (-(q : ℝ) * (ε / 4) ^ 2 / 2)
        ≤ 2 * (10 * (n : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      _ = 1 / (5 * (n : ℝ)) := by field_simp [ne_of_gt hn_pos]; ring
  let ratM : MetricDist ℚ :=
    { dist := fun a b => |(a : ℝ) - (b : ℝ)|
      nonneg := fun _ _ => abs_nonneg _
      self := fun _ => by simp
      symm := fun _ _ => abs_sub_comm _ _
      triangle := fun a b c => abs_sub_le (a : ℝ) (b : ℝ) (c : ℝ) }
  let dRat (x : Assignment n) : ℚ := (hammingWt x : ℚ) / (n : ℚ)
  let mkSamp (B : Fin q → Fin n) : QueryDT (Fin n) Bool ℚ :=
    countQueriesDT (List.ofFn B) 0 fun c => .leaf ((c : ℚ) / (q : ℚ))
  let allB : List (Fin q → Fin n) := (Finset.univ : Finset (Fin q → Fin n)).toList
  have hallB_len : allB.length = n ^ q := by
    dsimp only [allB]
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let wB : ℝ := 1 / (n : ℝ) ^ q
  let Ramp : RandDT n ℚ :=
    { entries := allB.map fun B => (wB, mkSamp B)
      nonneg := by
        intro e he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩
        exact div_nonneg zero_le_one (le_of_lt hnq_pos)
      sum_one := by
        rw [List.map_map]; dsimp only [Function.comp_def]
        have hconst : ∀ L : List (Fin q → Fin n), (L.map fun _ => wB).sum = (L.length : ℝ) * wB := by
          intro L; induction L with
          | nil => simp
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
              Nat.cast_one, ih]; ring
        rw [hconst, hallB_len]; dsimp only [wB]; push_cast; field_simp [ne_of_gt hnq_pos] }
  have hRamp_depth : Ramp.depth ≤ q := by
    refine RandDT.depth_le_of_all Ramp q fun e he => ?_
    rcases List.mem_map.mp he with ⟨B, _, rfl⟩
    exact (countQueriesDT_leaf_depth_le (List.ofFn B) 0 _).trans (by rw [List.length_ofFn])
  have hRamp_err : ∀ x : Assignment n, True →
      Ramp.expect (fun t => if ε / 4 < ratM.dist (t.eval x) (dRat x) then 1 else 0) ≤
        1 / (5 * (n : ℝ)) := by
    intro x _
    have hsum_eq : Ramp.expect (fun t => if ε / 4 < ratM.dist (t.eval x) (dRat x) then 1 else 0) =
        wB * ((Finset.univ.filter fun B : Fin q → Fin n =>
          ε / 4 < |(∑ a : Fin q, if x (B a) then (1 : ℝ) else 0) / (q : ℝ) -
            (hammingWt x : ℝ) / (n : ℝ)|).card : ℝ) := by
      dsimp only [FinDist.expect, Ramp]
      rw [List.map_map]; dsimp only [Function.comp_def]
      have hlist : (allB.map fun B => wB * if ε / 4 < ratM.dist ((mkSamp B).eval x) (dRat x) then (1 : ℝ) else 0).sum =
          ∑ B : Fin q → Fin n, wB * if ε / 4 < ratM.dist ((mkSamp B).eval x) (dRat x) then (1 : ℝ) else 0 := by
        dsimp only [allB, Finset.toList]
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]; rfl
      rw [hlist, ← Finset.mul_sum]
      congr 1
      have hrew : ∀ B : Fin q → Fin n,
          (if ε / 4 < ratM.dist ((mkSamp B).eval x) (dRat x) then (1 : ℝ) else 0) =
            if ε / 4 < |(∑ a : Fin q, if x (B a) then (1 : ℝ) else 0) / (q : ℝ) -
              (hammingWt x : ℝ) / (n : ℝ)| then 1 else 0 := by
        intro B
        have heval : ((mkSamp B).eval x : ℝ) = (∑ a : Fin q, if x (B a) then (1 : ℝ) else 0) / (q : ℝ) := by
          dsimp only [mkSamp]
          rw [(countQueriesDT_spec (List.ofFn B) 0 _ x).1]
          simp only [QueryDT.eval, Nat.zero_add]; push_cast
          congr 1
          have hlen : ∀ (k : Nat) (f : Fin k → Fin n),
              ((List.ofFn f).filter fun i => x i).length =
                (Finset.univ.filter fun a : Fin k => x (f a) = true).card := by
            intro k; induction k with
            | zero => intro _; simp
            | succ k ih =>
                intro f; rw [List.ofFn_succ, List.filter_cons]
                have h1 := Fin.sum_univ_succ (fun a : Fin (k + 1) => if x (f a) = true then 1 else 0)
                simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at h1
                rw [h1, ← ih (fun a => f a.succ)]
                cases x (f 0)
                · simp
                · simp; omega
          rw [hlen q B, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hdist_eq : ratM.dist ((mkSamp B).eval x) (dRat x) =
            |(∑ a : Fin q, if x (B a) then (1 : ℝ) else 0) / (q : ℝ) - (hammingWt x : ℝ) / (n : ℝ)| := by
          dsimp only [ratM, dRat]; rw [heval]; push_cast; rfl
        by_cases hlt : ε / 4 < ratM.dist ((mkSamp B).eval x) (dRat x)
        · have hlt' : ε / 4 < |(∑ a : Fin q, if x (B a) then (1 : ℝ) else 0) / (q : ℝ) -
              (hammingWt x : ℝ) / (n : ℝ)| := hdist_eq ▸ hlt
          simp only [hlt, hlt', ↓reduceIte]
        · have hlt' : ¬ (ε / 4 < |(∑ a : Fin q, if x (B a) then (1 : ℝ) else 0) / (q : ℝ) -
              (hammingWt x : ℝ) / (n : ℝ)|) := hdist_eq ▸ hlt
          simp only [hlt, hlt', ↓reduceIte]
      simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    have hhoef := (hoeffding_sample_count_le hn hq1 x (δ := ε / 4) (by linarith)).trans
      (mul_le_mul_of_nonneg_right htail (by positivity))
    dsimp only [wB]
    rw [one_div_mul_eq_div, div_le_iff₀ hnq_pos]
    exact hhoef
  obtain ⟨pCanon, Alg, hp, herr, hcost⟩ :=
    metric_avg_pseudodet_of_amp_sampler hn ratM (fun _ => True) dRat hε Ramp hRamp_depth hRamp_err
      D (fun _ _ => trivial)
  refine ⟨pCanon, Alg, fun x _ => ?_, herr, hcost⟩
  have h1 := hp x trivial
  dsimp only [metricApproxRel, ratM, dRat] at h1
  push_cast at h1; exact h1

/-- **Explicit 3-Point Metric Counterexample Witness for `[GIP21-E7]` (`Theorem 28` `3×` Ball-Center
Inflation):**
On `{0, 1, 2}` with line metric `d(0, 1) = 1/4`, `d(1, 2) = 1/2`, `d(0, 2) = 3/4` (scaled by `ε`),
a strict-majority ball-center aggregation over `ε/4`-accurate points (`{0, 1}` at distance `1/4`
from `0`) combined with the `2 * (ε/4)` ball radius accepts `2` at distance `3ε/4`, and a second
`2 * (3ε/4)` triangle step reaches `9ε/4 > ε`. -/
theorem gip21_e7_metric_ball_counterexample :
    ∃ (M : MetricDist (Fin 3)) (xStar yBad : Fin 3),
      M.dist 0 1 = 1 / 4 ∧ M.dist 1 2 = 1 / 2 ∧ M.dist xStar yBad = 3 / 4 ∧
      (3 : ℝ) * (3 / 4) > 1 := by
  let pos : Fin 3 → ℝ
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1 / 4
    | ⟨2, _⟩ => 3 / 4
  let M : MetricDist (Fin 3) :=
    { dist := fun a b => |pos a - pos b|
      nonneg := fun _ _ => abs_nonneg _
      self := fun _ => by simp
      symm := fun _ _ => abs_sub_comm _ _
      triangle := fun a b c => abs_sub_le (pos a) (pos b) (pos c) }
  refine ⟨M, 0, 2, ?_, ?_, ?_, by norm_num⟩ <;> simp [M, pos] <;> norm_num

/-- Metric ball-center aggregator over `k` outputs `ys : Fin k → O` at radius `2 * r`: returns
the first `ys i` whose closed `2 * r`-ball contains strictly more than `k / 2` points, else `ys 0`. -/
noncomputable def metricBallCenter {k : Nat} (hk : 1 ≤ k) {O : Type} (M : MetricDist O) (r : ℝ)
    (ys : Fin k → O) : O := by
  classical
  exact if h : ∃ i : Fin k,
      k < 2 * (Finset.univ.filter fun j : Fin k => M.dist (ys i) (ys j) ≤ 2 * r).card
    then ys (Classical.choose h)
    else ys ⟨0, hk⟩

/-- Soundness of `metricBallCenter`: if strictly more than `k / 2` points lie within `r` of `target`,
then `metricBallCenter` lies within `3 * r` of `target` (the exact `3×` triangle-inequality factor!). -/
theorem metricBallCenter_spec {k : Nat} (hk : 1 ≤ k) {O : Type} (M : MetricDist O) (r : ℝ)
    (ys : Fin k → O) (target : O)
    (hmaj : k < 2 * (Finset.univ.filter fun j : Fin k => M.dist (ys j) target ≤ r).card) :
    M.dist (metricBallCenter hk M r ys) target ≤ 3 * r := by
  classical
  let G : Finset (Fin k) := Finset.univ.filter fun j : Fin k => M.dist (ys j) target ≤ r
  have hG_maj : k < 2 * G.card := hmaj
  have hG_ne : G.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i0, hi0⟩ := hG_ne
  have hex : ∃ i : Fin k, k < 2 * (Finset.univ.filter fun j : Fin k => M.dist (ys i) (ys j) ≤ 2 * r).card := by
    refine ⟨i0, lt_of_lt_of_le hmaj (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_))⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    have h1 := (Finset.mem_filter.mp hi0).2
    have h2 := (Finset.mem_filter.mp hj).2
    have htri := M.triangle (ys i0) target (ys j)
    rw [M.symm target (ys j)] at htri
    linarith
  have hchoose : ∃ iStar : Fin k, metricBallCenter hk M r ys = ys iStar ∧
      k < 2 * (Finset.univ.filter fun j : Fin k => M.dist (ys iStar) (ys j) ≤ 2 * r).card := by
    dsimp only [metricBallCenter]
    simp only [hex, ↓reduceDIte]
    exact ⟨Classical.choose hex, rfl, Classical.choose_spec hex⟩
  obtain ⟨iStar, hEq, hB_maj⟩ := hchoose
  rw [hEq]
  let B : Finset (Fin k) := Finset.univ.filter fun j : Fin k => M.dist (ys iStar) (ys j) ≤ 2 * r
  have hB_maj' : k < 2 * B.card := hB_maj
  have hnd : ¬ Disjoint G B := by
    intro hdisj
    have hle := Finset.card_le_univ (G ∪ B)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨j, hjG, hjB⟩ := hnd
  have h1 := (Finset.mem_filter.mp hjB).2
  have h2 := (Finset.mem_filter.mp hjG).2
  have htri := M.triangle (ys iStar) (ys j) target
  linarith

/-- Sequential composition of `k` decision trees `ts : Fin k → QueryDT (Fin n) Bool O` feeding their
tuple of outputs into a combiner `comb : (Fin k → O) → Out`. -/
def seqTupleDT {n : Nat} {O Out : Type} :
    (k : Nat) → (Fin k → QueryDT (Fin n) Bool O) → ((Fin k → O) → Out) → QueryDT (Fin n) Bool Out
  | 0, _, comb => .leaf (comb fun i => Fin.elim0 i)
  | k + 1, ts, comb =>
      dtBind (ts 0) fun y0 =>
        seqTupleDT k (fun i => ts i.succ) fun ys => comb (Fin.cons y0 ys)

/-- Evaluation and depth of `seqTupleDT`. -/
theorem seqTupleDT_spec {n : Nat} {O Out : Type} :
    ∀ (k : Nat) (ts : Fin k → QueryDT (Fin n) Bool O) (comb : (Fin k → O) → Out) (x : Assignment n),
      (seqTupleDT k ts comb).eval x = comb (fun i => (ts i).eval x) ∧
      ∀ q : Nat, (∀ i, dtDepth (ts i) ≤ q) → dtDepth (seqTupleDT k ts comb) ≤ k * q
  | 0, _, comb, _ => ⟨by simp [seqTupleDT, QueryDT.eval]; congr 1; funext i; exact Fin.elim0 i,
      fun _ _ => by simp [seqTupleDT, dtDepth]⟩
  | k + 1, ts, comb, x => by
      have ih := seqTupleDT_spec k (fun i => ts i.succ) (fun ys => comb (Fin.cons ((ts 0).eval x) ys)) x
      refine ⟨?_, ?_⟩
      · dsimp only [seqTupleDT]
        rw [dtBind_eval, ih.1]
        congr 1; funext i
        refine Fin.cases rfl (fun _ => rfl) i
      · intro q hq
        dsimp only [seqTupleDT]
        refine (dtBind_depth_le (ts 0) _ (d₂ := k * q) fun y0 => ?_).trans ?_
        · exact (seqTupleDT_spec k (fun i => ts i.succ) (fun ys => comb (Fin.cons y0 ys)) x).2 q
            fun i => hq i.succ
        · have h0 := hq 0
          rw [Nat.add_one_mul]; omega

/-- **GIP '21 Theorem 28 (Repaired `ε / 12` Metric Average-Case Pseudodeterministic Simulation,
`[GIP21-E7]`):**
Let `(O, M)` be any metric space, `ε > 0`, `f : Assignment n → O` (`n ≥ 1`), and `R : RandDT n O`
a depth-`≤ q` randomized query algorithm achieving `M.dist (t.eval x) (f x) ≤ ε / 12` with
probability `≥ 2 / 3` on every `x ∈ Dom`. Then for every distribution `D` supported on `Dom`,
setting `k := 12 * (Nat.clog 2 (5 * n) + 1)`, the `ε`-approximation problem for `f` is solvable on
average over `D` by a `1/5`-error (hence `1/3`-error) pseudodeterministic algorithm with expected
query complexity at most `2 * (k * q) + 2 / 5 = O(q * log n)`. -/
theorem theorem28_metric_avg_pseudodet {n q : Nat} {O : Type} (hn : 1 ≤ n)
    (M : MetricDist O) (Dom : Assignment n → Prop) (f : Assignment n → O)
    {ε : ℝ} (hε : 0 < ε) (R : RandDT n O) (hR_depth : R.depth ≤ q)
    (hR_err : ∀ x, Dom x → R.expect (fun t => if M.dist (t.eval x) (f x) ≤ ε / 12 then 0 else 1) ≤ 1 / 3)
    (D : FinDist (Assignment n)) (hsupp : SupportedOn D Dom) :
    let k := 12 * (Nat.clog 2 (5 * n) + 1)
    AvgBoundedPseudodetSolvable (metricApproxRel M Dom f ε (le_of_lt hε)) D
      (2 * ((k * q : Nat) : ℝ) + 2 / 5) := by
  classical
  intro k
  let mk := Nat.clog 2 (5 * n) + 1
  have hk1 : 1 ≤ k := by dsimp only [k, mk]; omega
  let Rk := finDistPow R k
  let Ramp : RandDT n O :=
    Rk.map fun ts => seqTupleDT k ts (metricBallCenter hk1 M (ε / 12))
  have hRamp_depth : Ramp.depth ≤ k * q := by
    refine RandDT.depth_le_of_all Ramp (k * q) fun e he => ?_
    dsimp only [Ramp, FinDist.map] at he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    have hmem : ∀ i : Fin k, dtDepth (e'.2 i) ≤ q := by
      intro i
      have hgen : ∀ (m : Nat) (e0 : ℝ × (Fin m → QueryDT (Fin n) Bool O)),
          e0 ∈ (finDistPow R m).entries → ∀ j : Fin m, ∃ er ∈ R.entries, er.2 = e0.2 j := by
        intro m; induction m with
        | zero => intro _ _ j; exact Fin.elim0 j
        | succ m ih =>
            intro e0 he0 j
            dsimp only [finDistPow, FinDist.map, finDistProd] at he0
            rcases List.mem_map.mp he0 with ⟨ep, hep, rfl⟩
            rcases List.mem_flatMap.mp hep with ⟨e1, he1, h2⟩
            rcases List.mem_map.mp h2 with ⟨e2, he2, rfl⟩
            refine Fin.cases ⟨e1, he1, rfl⟩ (fun j' => ?_) j
            simpa using ih e2 he2 j'
      obtain ⟨er, her, heq⟩ := hgen k e' he' i
      rw [← heq]
      exact (R.dtDepth_le_depth er her).trans hR_depth
    exact (seqTupleDT_spec k e'.2 _ (fun _ => false)).2 q hmem
  have hRamp_err : ∀ x, Dom x →
      Ramp.expect (fun t => if ε / 4 < M.dist (t.eval x) (f x) then 1 else 0) ≤ 1 / (5 * (n : ℝ)) := by
    intro x hx
    dsimp only [Ramp]
    rw [FinDist.expect_map]
    have hpt : ∀ e ∈ Rk.entries,
        (2 : ℝ) ^ (6 * mk) *
          (if ε / 4 < M.dist ((seqTupleDT k e.2 (metricBallCenter hk1 M (ε / 12))).eval x) (f x)
            then (1 : ℝ) else 0) ≤
        ∏ i : Fin k, if M.dist ((e.2 i).eval x) (f x) ≤ ε / 12 then (1 : ℝ) else 2 := by
      intro e _
      rw [(seqTupleDT_spec k e.2 _ x).1]
      by_cases hbad : ε / 4 < M.dist (metricBallCenter hk1 M (ε / 12) (fun i => (e.2 i).eval x)) (f x)
      · simp only [hbad, ↓reduceIte, mul_one]
        have hnot_maj : ¬ (k < 2 * (Finset.univ.filter fun j : Fin k =>
            M.dist ((e.2 j).eval x) (f x) ≤ ε / 12).card) := by
          intro hmaj
          have h3 := metricBallCenter_spec hk1 M (ε / 12) (fun i => (e.2 i).eval x) (f x) hmaj
          linarith
        have hfail_ge : 6 * mk ≤ (Finset.univ.filter fun j : Fin k =>
            ¬ M.dist ((e.2 j).eval x) (f x) ≤ ε / 12).card := by
          have hdisj : Disjoint (Finset.univ.filter fun j : Fin k => M.dist ((e.2 j).eval x) (f x) ≤ ε / 12)
              (Finset.univ.filter fun j : Fin k => ¬ M.dist ((e.2 j).eval x) (f x) ≤ ε / 12) := by
            rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2 h1
          have hunion : (Finset.univ.filter fun j : Fin k => M.dist ((e.2 j).eval x) (f x) ≤ ε / 12) ∪
              (Finset.univ.filter fun j : Fin k => ¬ M.dist ((e.2 j).eval x) (f x) ≤ ε / 12) = Finset.univ := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact em _
          have hadd := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
          omega
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hfail_ge
      · simp only [hbad, ↓reduceIte, mul_zero]
        exact Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num
    have hexp := FinDist.expect_le_expect Rk
      (f := fun ts => (2 : ℝ) ^ (6 * mk) *
        if ε / 4 < M.dist ((seqTupleDT k ts (metricBallCenter hk1 M (ε / 12))).eval x) (f x)
          then (1 : ℝ) else 0)
      (g := fun ts => ∏ i : Fin k, if M.dist ((ts i).eval x) (f x) ≤ ε / 12 then (1 : ℝ) else 2) hpt
    dsimp only [Rk] at hexp
    rw [FinDist.expect_const_mul,
      finDistPow_expect_prod R (fun t => if M.dist (t.eval x) (f x) ≤ ε / 12 then (1 : ℝ) else 2) k] at hexp
    have hone : R.expect (fun t => if M.dist (t.eval x) (f x) ≤ ε / 12 then (1 : ℝ) else 2) ≤ 4 / 3 := by
      have hrew : (fun t : QueryDT (Fin n) Bool O =>
          if M.dist (t.eval x) (f x) ≤ ε / 12 then (1 : ℝ) else 2) =
          fun t => 1 + if M.dist (t.eval x) (f x) ≤ ε / 12 then 0 else 1 := by
        funext t; split_ifs <;> norm_num
      rw [hrew, finDist_expect_add, finDist_expect_const]
      linarith [hR_err x hx]
    have hone_nn : 0 ≤ R.expect (fun t => if M.dist (t.eval x) (f x) ≤ ε / 12 then (1 : ℝ) else 2) :=
      finDist_expect_nonneg R _ fun _ _ => by split_ifs <;> norm_num
    have hpow_le : (R.expect fun t => if M.dist (t.eval x) (f x) ≤ ε / 12 then (1 : ℝ) else 2) ^ k ≤
        (4 / 3 : ℝ) ^ (12 * mk) := pow_le_pow_left₀ hone_nn hone k
    have h89 : ((8 / 9 : ℝ) ^ 6) ≤ 1 / 2 := by
      have hw := gip21_e7_amp_witness.2
      have hcast : (2 : ℝ) * 8 ^ 6 < 9 ^ 6 := by exact_mod_cast hw
      norm_num
    have h5n_le : (5 * n : Nat) ≤ 2 ^ mk := by
      dsimp only [mk]
      exact (Nat.le_pow_clog (b := 2) (by decide) (5 * n)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (6 * mk) := by positivity
    have hdiv : ((4 / 3 : ℝ) ^ (12 * mk)) / ((2 : ℝ) ^ (6 * mk)) ≤ 1 / (5 * (n : ℝ)) := by
      have halg : ((4 / 3 : ℝ) ^ (12 * mk)) / ((2 : ℝ) ^ (6 * mk)) = ((8 / 9 : ℝ) ^ 6) ^ mk := by
        have h1 : (4 / 3 : ℝ) ^ (12 * mk) = ((16 / 9 : ℝ) ^ 6) ^ mk := by
          rw [show 12 * mk = 2 * (6 * mk) by omega, pow_mul, pow_mul]; norm_num
        have h2 : (2 : ℝ) ^ (6 * mk) = ((2 : ℝ) ^ 6) ^ mk := by rw [pow_mul]
        rw [h1, h2, ← div_pow, ← div_pow]; norm_num
      rw [halg]
      calc ((8 / 9 : ℝ) ^ 6) ^ mk ≤ (1 / 2 : ℝ) ^ mk := pow_le_pow_left₀ (by positivity) h89 mk
        _ = 1 / (2 : ℝ) ^ mk := by rw [one_div_pow]
        _ ≤ 1 / (5 * (n : ℝ)) := by
            rw [one_div_le_one_div (by positivity) (by positivity)]
            exact_mod_cast h5n_le
    calc Rk.expect (fun ts =>
            if ε / 4 < M.dist ((seqTupleDT k ts (metricBallCenter hk1 M (ε / 12))).eval x) (f x)
            then 1 else 0)
        ≤ ((4 / 3 : ℝ) ^ (12 * mk)) / ((2 : ℝ) ^ (6 * mk)) := by
            rw [le_div_iff₀' h2pos]; exact hexp.trans hpow_le
      _ ≤ 1 / (5 * (n : ℝ)) := hdiv
  exact metric_avg_pseudodet_of_amp_sampler hn M Dom f hε Ramp hRamp_depth hRamp_err D hsupp

/-- **GIP '21 Proposition 29 (`ε`-HWE Zero-Error Average-Case Lower Bound `Ω(n)`):**
For every `n ≥ 1`, every `0 ≤ ε < 1 / 2`, and every distribution `D` assigning positive weight to
every `n`-bit string, any zero-error randomized algorithm solving `hweRel n hn ε` on average over
`D` has expected query complexity at least `(2 / 3) * (1 - 2 * ε) * n`. -/
theorem proposition29_hwe_zero_error_avg_lb {n : Nat} (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : 2 * ε < 1)
    (D : FinDist (Assignment n))
    (hfull : ∀ x : Assignment n, ∃ e ∈ D.entries, e.2 = x ∧ 0 < e.1)
    (q : ℝ) (hsol : AvgZeroErrorSolvable (hweRel n hn ε hε0) D q) :
    (2 / 3 : ℝ) * (1 - 2 * ε) * (n : ℝ) ≤ q := by
  classical
  have _ := hfull
  obtain ⟨A, hA_sol, hA_cost⟩ := hsol
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpath_lb : ∀ (e : ℝ × QueryDT (Fin n) Bool (Option ℚ)), e ∈ A.entries → 0 < e.1 →
      ∀ (x : Assignment n) (y : ℚ), e.2.eval x = some y →
        (1 - 2 * ε) * (n : ℝ) ≤ (dtCost e.2 x : ℝ) := by
    intro e he hpos x y hev
    let Q := dtQueries e.2 x
    let x₀ : Assignment n := fun v => if v ∈ Q then x v else false
    let x₁ : Assignment n := fun v => if v ∈ Q then x v else true
    have h0_eval : e.2.eval x₀ = some y := by
      have hag := (dtEval_eq_of_agree e.2 (x := x) (y := x₀) fun v hv => by
        dsimp only [x₀]; simp only [show v ∈ Q from hv, ↓reduceIte]).1
      rw [← hag, hev]
    have h1_eval : e.2.eval x₁ = some y := by
      have hag := (dtEval_eq_of_agree e.2 (x := x) (y := x₁) fun v hv => by
        dsimp only [x₁]; simp only [show v ∈ Q from hv, ↓reduceIte]).1
      rw [← hag, hev]
    have hrel0 : |(y : ℝ) - (hammingWt x₀ : ℝ) / (n : ℝ)| ≤ ε :=
      (hA_sol x₀ trivial).1 e he hpos y h0_eval
    have hrel1 : |(y : ℝ) - (hammingWt x₁ : ℝ) / (n : ℝ)| ≤ ε :=
      (hA_sol x₁ trivial).1 e he hpos y h1_eval
    have hwt_diff : hammingWt x₁ = hammingWt x₀ + (n - Q.card) := by
      dsimp only [hammingWt]
      have hdisj : Disjoint (Finset.univ.filter fun v : Fin n => x₀ v = true) (Finset.univ \ Q) := by
        rw [Finset.disjoint_left]
        intro v hv0 hvQ
        have hv_nin : v ∉ Q := (Finset.mem_sdiff.mp hvQ).2
        have ht := (Finset.mem_filter.mp hv0).2
        simp [x₀, hv_nin] at ht
      have hunion : (Finset.univ.filter fun v : Fin n => x₁ v = true) =
          (Finset.univ.filter fun v : Fin n => x₀ v = true) ∪ (Finset.univ \ Q) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
          x₁, x₀]
        by_cases hv : v ∈ Q <;> simp [hv]
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, Fintype.card_fin]
    have hdiff_le : ((n - Q.card : Nat) : ℝ) / (n : ℝ) ≤ 2 * ε := by
      have htri := abs_sub_le ((hammingWt x₁ : ℝ) / (n : ℝ)) (y : ℝ) ((hammingWt x₀ : ℝ) / (n : ℝ))
      rw [abs_sub_comm ((hammingWt x₁ : ℝ) / (n : ℝ)) (y : ℝ)] at htri
      have hge : ((n - Q.card : Nat) : ℝ) / (n : ℝ) =
          (hammingWt x₁ : ℝ) / (n : ℝ) - (hammingWt x₀ : ℝ) / (n : ℝ) := by
        rw [hwt_diff]; push_cast; ring
      have hnn : 0 ≤ ((n - Q.card : Nat) : ℝ) / (n : ℝ) := by positivity
      have habs : |((hammingWt x₁ : ℝ) / (n : ℝ) - (hammingWt x₀ : ℝ) / (n : ℝ))| =
          ((n - Q.card : Nat) : ℝ) / (n : ℝ) := by rw [← hge, abs_of_nonneg hnn]
      linarith
    have hQle : Q.card ≤ n := (Finset.card_le_univ Q).trans (by simp)
    have hQ_ge : (1 - 2 * ε) * (n : ℝ) ≤ (Q.card : ℝ) := by
      rw [div_le_iff₀ hn_pos] at hdiff_le
      have hcast : ((n - Q.card : Nat) : ℝ) = (n : ℝ) - (Q.card : ℝ) := Nat.cast_sub hQle
      linarith
    have hQ_cost : (Q.card : ℝ) ≤ (dtCost e.2 x : ℝ) := by
      exact_mod_cast dtQueries_card_le_dtCost e.2 x
    linarith
  have hper_x : ∀ x : Assignment n,
      (2 / 3 : ℝ) * (1 - 2 * ε) * (n : ℝ) ≤ A.expect fun t => (dtCost t x : ℝ) := by
    intro x
    have hpt : ∀ e ∈ A.entries,
        e.1 * (((1 - 2 * ε) * (n : ℝ)) * if (e.2.eval x).isSome then 1 else 0) ≤
          e.1 * (dtCost e.2 x : ℝ) := by
      intro e he
      have he_nn := A.nonneg e he
      rcases eq_or_lt_of_le he_nn with he0 | hpos
      · rw [← he0]; simp
      · refine mul_le_mul_of_nonneg_left ?_ he_nn
        cases hev : e.2.eval x with
        | none => simp [Nat.cast_nonneg]
        | some y =>
            simp only [Option.isSome_some, ↓reduceIte, mul_one]
            exact hpath_lb e he hpos x y hev
    have hsum_le : A.expect (fun t => ((1 - 2 * ε) * (n : ℝ)) * if (t.eval x).isSome then 1 else 0) ≤
        A.expect fun t => (dtCost t x : ℝ) := by
      dsimp only [FinDist.expect]
      have hL : ∀ L : List (ℝ × QueryDT (Fin n) Bool (Option ℚ)),
          (∀ e ∈ L, e.1 * (((1 - 2 * ε) * (n : ℝ)) * if (e.2.eval x).isSome then 1 else 0) ≤
            e.1 * (dtCost e.2 x : ℝ)) →
          (L.map fun e => e.1 * (((1 - 2 * ε) * (n : ℝ)) * if (e.2.eval x).isSome then 1 else 0)).sum ≤
            (L.map fun e => e.1 * (dtCost e.2 x : ℝ)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons e rest ih =>
            intro hL; simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hL e List.mem_cons_self)
              (ih fun e' h' => hL e' (List.mem_cons_of_mem e h'))
      exact hL A.entries hpt
    rw [FinDist.expect_const_mul] at hsum_le
    have h23 := (hA_sol x trivial).2
    have hfactor : 0 < (1 - 2 * ε) * (n : ℝ) := mul_pos (by linarith) hn_pos
    nlinarith
  have htot := FinDist.expect_le_expect D (f := fun _ => (2 / 3 : ℝ) * (1 - 2 * ε) * (n : ℝ))
    (g := fun x => A.expect fun t => (dtCost t x : ℝ)) fun e _ => hper_x e.2
  rw [finDist_expect_const] at htot
  exact htot.trans hA_cost

end AverageCaseSimulations

end PNP.GIP21PseudodetAvgCaseCore
