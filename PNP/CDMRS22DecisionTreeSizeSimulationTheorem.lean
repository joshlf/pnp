/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CDMRS22BlockNumberAndSubcubeCoverCore

/-!
# Decision-Tree Size Simulation, `(∧, ∨)`-Trees, and Spread-Sensitivity Bounds (CDMRS '22, §3–§4.1 & App. A.3)

This module proves the main simulation theorems and spread-sensitivity lower bounds of
Arkadev Chattopadhyay, Yogesh Dahiya, Nikhil S. Mande, Jaikumar Radhakrishnan, and Swagato Sanyal,
*"Randomized versus Deterministic Decision Tree Size"*, *ECCC* TR22-185
(`https://eccc.weizmann.ac.il/report/2022/185/`) and *STOC '23*
(`https://doi.org/10.1145/3564246.3585199`):

1. **Error Amplification & Theorem 3.1 (`thm_3_1_coverNum_and_dSizeDT`):**
   - Proves `rSizeDT_one_tenth_le_pow` (`RSize^{dt}_{1/10}(f) ≤ RSize^{dt}_{1/3}(f)^41`) via
     multiplicative exponential Chernoff/Markov over `41` repetitions (`(33 / 35)^41 ≤ 1 / 10`).
   - Proves **Theorem 3.1**: `log N(f) = O((log RSize)^2 log n)` and
     `log DSize^{dt}(f) = O((log RSize)^4 log^3 n)`, in both exact `Nat.clog 2` exponential form and
     `Real.logb 2` form.
2. **Monotone Improvement (`Theorem 3.4`, `thm_3_4_monotone_dt_size`):**
   - Establishes `N(f) ≤ 2 * #bs(f)` for non-constant monotone `f`, yielding
     `log N(f) = O(log RSize · log n)` and `log DSize^{dt}(f) = O((log RSize)^2 · log^3 n)`.
3. **`(∧, ∨)`-Decision Trees & Section 4.1 Simulation (`[CDMRS22-E2]`, `[CDMRS22-E4]`):**
   - Defines `AndOrQuery`, `AndOrDT`, `dAndOrDT`, and `rAndOrDT`.
   - Proves **Repaired Lemma 4.3 (`[CDMRS22-E2]`)**: internal-node centroid balancing (`m = L - 1`)
     gives depth `≤ 3 · ⌈log₂ L⌉` (`2^(3 ⌈log₂ L⌉) ≤ L^4`, `≤ 4 log₂ L`).
   - Proves **Repaired Lemma 4.4 (`[CDMRS22-E4]`)**: `(∧, ∨)`-to-ordinary-DT compilation with
     `d_eff = min d n`, giving `dtLeaves ≤ binomSum n d_eff ≤ (n + 1)^d_eff` and `≤ C(n + d_eff, d_eff)`.
   - Proves **Lemma 4.2** and **Theorem 4.1** (`D^{(∧,∨)-dt}(f) = O(R^{(∧,∨)-dt}(f)^4 log^7 n)`).
4. **Appendix A.3 Spread-Sensitivity Lower Bounds (`Thm A.7`, `Thm A.9`, `Cor A.10`, `Thm A.11`):**
   - Proves direct rational averaging (`prop_c_1_dSize_mu_le_rSize`), both unpolarized and
     directional **Theorem A.7** (`2 / 5 ≤ RSize^{dt}_{1/10}(f) · κ`), **Theorem A.9** for symmetric
     functions, **Corollary A.10** for `Maj_n`, and **Theorem A.11** for `Eq_n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.CDMRS22DecisionTreeSizeSimulationTheorem

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtLeaves dtLeaves_pos dtComputeFn
  HasDTDepth)
open PNP.KLMY21MonomialHittingSetLPAndMBS (assignZero assignOne)
open PNP.CDMRS22BlockNumberAndSubcubeCoverCore

/-! ## Section 1: Base Bounds, `41`-Run Amplification, & Theorem 3.1 -/

/-- If `f` is constant, then `dSizeDT f = 1`. -/
theorem dSizeDT_eq_one_of_const {n : ℕ} {f : Assignment n → Bool}
    (hc : ∀ x y : Assignment n, f x = f y) : dSizeDT f = 1 := by
  have h1 : dSizeDT f ≤ 1 := (dSizeDT_le_iff f 1).mpr
    ⟨.leaf (f (assignZero n)), le_refl 1,
      fun x => by simp [PNP.QueryTFNP.QueryDT.eval, hc (assignZero n) x]⟩
  have hge := one_le_dSizeDT f
  omega

/-- If `f` is constant and `0 ≤ ε`, then `rSizeDT f ε hε = 1`. -/
theorem rSizeDT_eq_one_of_const {n : ℕ} {f : Assignment n → Bool} {ε : ℚ} (hε : 0 ≤ ε)
    (hc : ∀ x y : Assignment n, f x = f y) : rSizeDT f ε hε = 1 := by
  have h1 : rSizeDT f ε hε ≤ 1 := rSizeDT_le_of_hasRandDTSize hε
    ⟨RatFinDist.pure (.leaf (f (assignZero n))),
      by dsimp [RandDT.size, RatFinDist.pure, dtLeaves]; simp,
      fun x => by
        dsimp only [RandDT.errProb, RatFinDist.prob, RatFinDist.expect, RatFinDist.pure]
        simp [PNP.QueryTFNP.QueryDT.eval, hc (assignZero n) x]; exact hε⟩
  have hge := one_le_rSizeDT f ε hε
  omega

/-- Monotonicity of `rSizeDT` in the error parameter `ε`. -/
theorem rSizeDT_mono_err {n : ℕ} (f : Assignment n → Bool) {ε₁ ε₂ : ℚ}
    (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (hle : ε₁ ≤ ε₂) :
    rSizeDT f ε₂ h2 ≤ rSizeDT f ε₁ h1 := by
  obtain ⟨T, hTs, hTe⟩ := rSizeDT_spec f ε₁ h1
  exact rSizeDT_le_of_hasRandDTSize h2 ⟨T, hTs, fun x => (hTe x).trans hle⟩

/-- If `2 ≤ rSizeDT f ε hε` with `ε < 1 / 2`, then `1 ≤ n`. -/
theorem one_le_dim_of_two_le_rSizeDT {n : ℕ} {f : Assignment n → Bool} {ε : ℚ}
    (hε0 : 0 ≤ ε) (_hε : ε < 1 / 2) (hs : 2 ≤ rSizeDT f ε hε0) : 1 ≤ n := by
  by_contra hn0
  have hnz : n = 0 := by omega
  subst hnz
  have hconst : ∀ x y : Assignment 0, f x = f y := fun x y => by
    have hxy : x = y := funext fun i => Fin.elim0 i
    rw [hxy]
  have hr1 := rSizeDT_eq_one_of_const hε0 hconst
  omega

/-- Sequential composition of a query decision tree `t` with continuation `cont`. -/
def seqEvalDT {n : ℕ} {α β : Type} : QueryDT n α → (α → QueryDT n β) → QueryDT n β
  | .leaf a, cont => cont a
  | .branch q k, cont => .branch q fun b => seqEvalDT (k b) cont

/-- Evaluation law for `seqEvalDT`. -/
@[simp] theorem seqEvalDT_eval {n : ℕ} {α β : Type} (t : QueryDT n α) (cont : α → QueryDT n β)
    (x : Assignment n) : (seqEvalDT t cont).eval x = (cont (t.eval x)).eval x := by
  induction t with
  | leaf _ => rfl
  | branch q k ih => dsimp only [seqEvalDT, PNP.QueryTFNP.QueryDT.eval]; exact ih (x q)

/-- Leaf-count bound for `seqEvalDT`. -/
theorem dtLeaves_seqEvalDT_le {n : ℕ} {α β : Type} (t : QueryDT n α) (cont : α → QueryDT n β)
    {B : ℕ} (hB : ∀ a, dtLeaves (cont a) ≤ B) : dtLeaves (seqEvalDT t cont) ≤ dtLeaves t * B := by
  induction t with
  | leaf a => simp only [seqEvalDT, dtLeaves, Nat.one_mul]; exact hB a
  | branch q k ih =>
      simp only [seqEvalDT, dtLeaves, Nat.add_mul]
      exact Nat.add_le_add (ih false) (ih true)

/-- Majority vote decision tree executing a list `ts` of decision trees sequentially. -/
def majTreesAux {n : ℕ} : List (QueryDT n Bool) → ℕ → ℕ → QueryDT n Bool
  | [], tCnt, fCnt => .leaf (decide (fCnt ≤ tCnt))
  | t :: rest, tCnt, fCnt =>
      seqEvalDT t fun b =>
        if b then majTreesAux rest (tCnt + 1) fCnt else majTreesAux rest tCnt (fCnt + 1)

/-- Exact correctness characterization of `majTreesAux`. -/
theorem majTreesAux_eval {n : ℕ} (ts : List (QueryDT n Bool)) (tCnt fCnt : ℕ) (x : Assignment n) :
    (majTreesAux ts tCnt fCnt).eval x =
      decide (fCnt + ts.countP (fun t => !t.eval x) ≤ tCnt + ts.countP (fun t => t.eval x)) := by
  induction ts generalizing tCnt fCnt with
  | nil => simp [majTreesAux, PNP.QueryTFNP.QueryDT.eval]
  | cons t rest ih =>
      simp only [majTreesAux, seqEvalDT_eval, List.countP_cons]
      cases ht : t.eval x <;> simp [ht, ih] <;> omega

/-- Leaf-count bound for `majTreesAux`: at most `S ^ ts.length` when each tree has `≤ S` leaves. -/
theorem dtLeaves_majTreesAux_le {n : ℕ} (ts : List (QueryDT n Bool)) (tCnt fCnt S : ℕ)
    (hS : ∀ t ∈ ts, dtLeaves t ≤ S) : dtLeaves (majTreesAux ts tCnt fCnt) ≤ S ^ ts.length := by
  induction ts generalizing tCnt fCnt with
  | nil => simp [majTreesAux, dtLeaves]
  | cons t rest ih =>
      dsimp only [majTreesAux]
      rw [List.length_cons, pow_succ']
      refine (dtLeaves_seqEvalDT_le t _ (B := S ^ rest.length) fun b => ?_).trans ?_
      · cases b <;> exact ih _ _ fun u hu => hS u (List.mem_cons_of_mem t hu)
      · exact Nat.mul_le_mul_right _ (hS t List.mem_cons_self)

-- Multiplicative Chernoff product weight `∏ (if bad x then wBad else wOk)`.
private def chernoffProd {α : Type*} (wBad wOk : ℚ) (bad : α → Bool) : List α → ℚ
  | [] => 1
  | a :: rest => (if bad a then wBad else wOk) * chernoffProd wBad wOk bad rest

private theorem expect_repDist_chernoffProd {α : Type*} (D : RatFinDist α) (wBad wOk : ℚ)
    (bad : α → Bool) (k : ℕ) :
    (RatFinDist.repDist k D).expect (chernoffProd wBad wOk bad) =
      (D.expect fun a => if bad a then wBad else wOk) ^ k := by
  induction k with
  | zero => simp [RatFinDist.repDist, RatFinDist.pure, RatFinDist.expect, chernoffProd]
  | succ k ih =>
      have hexp_prod : ∀ (D₁ : RatFinDist α) (D₂ : RatFinDist (List α))
          (g₁ : α → ℚ) (g₂ : List α → ℚ),
          (D₁.prod D₂).expect (fun ab => g₁ ab.1 * g₂ ab.2) = D₁.expect g₁ * D₂.expect g₂ := by
        intro D₁ D₂ g₁ g₂
        dsimp only [RatFinDist.expect, RatFinDist.prod]
        have haux : ∀ L₁ : List (ℚ × α),
            ((L₁.flatMap fun e₁ => D₂.entries.map fun e₂ =>
              (e₁.1 * e₂.1, (e₁.2, e₂.2))).map fun e => e.1 * (g₁ e.2.1 * g₂ e.2.2)).sum =
            (L₁.map fun e₁ => e₁.1 * g₁ e₁.2).sum *
              (D₂.entries.map fun e₂ => e₂.1 * g₂ e₂.2).sum := by
          intro L₁
          induction L₁ with
          | nil => simp
          | cons e₁ rest ihL =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
                List.map_cons, List.sum_cons, Function.comp_def, ihL]
              have hin : (D₂.entries.map fun e₂ => e₁.1 * e₂.1 * (g₁ e₁.2 * g₂ e₂.2)).sum =
                  (e₁.1 * g₁ e₁.2) * (D₂.entries.map fun e₂ => e₂.1 * g₂ e₂.2).sum := by
                clear ihL
                induction D₂.entries with
                | nil => simp
                | cons e₂ r₂ ih₂ => simp only [List.map_cons, List.sum_cons, ih₂]; ring
              rw [hin, add_mul]
        exact haux D₁.entries
      have hmap : (RatFinDist.repDist (k + 1) D).expect (chernoffProd wBad wOk bad) =
          (D.prod (RatFinDist.repDist k D)).expect
            (fun ab => (if bad ab.1 then wBad else wOk) * chernoffProd wBad wOk bad ab.2) := by
        dsimp only [RatFinDist.repDist, RatFinDist.expect, RatFinDist.map]
        rw [List.map_map]
        rfl
      have hmul_prod := hexp_prod D (RatFinDist.repDist k D)
        (fun a => if bad a = true then wBad else wOk) (chernoffProd wBad wOk bad)
      rw [hmap, hmul_prod, ih, pow_succ']

private theorem chernoffProd_nonneg {α : Type*} {wBad wOk : ℚ} (hw1 : 0 ≤ wBad) (hw2 : 0 ≤ wOk)
    (bad : α → Bool) (xs : List α) : 0 ≤ chernoffProd wBad wOk bad xs := by
  induction xs with
  | nil => simp [chernoffProd]
  | cons a rest ih =>
      dsimp only [chernoffProd]
      refine mul_nonneg ?_ ih
      split_ifs <;> assumption

private theorem countP_compl_add {α : Type*} (p q : α → Bool)
    (hc : ∀ a, p a = !q a) : ∀ L : List α, L.countP p + L.countP q = L.length
  | [] => by simp
  | a :: rest => by
      simp only [List.countP_cons, List.length_cons, hc a]
      have ih := countP_compl_add p q hc rest
      cases hq : q a <;> simp [hq] <;> omega

private theorem chernoffProd_ge_one_of_countP {α : Type*} (bad : α → Bool) (xs : List α)
    (hcnt : xs.length ≤ 2 * xs.countP bad) :
    (1 : ℚ) ≤ chernoffProd (7 / 5) (5 / 7) bad xs := by
  have hpow : ∀ L : List α,
      chernoffProd (7 / 5) (5 / 7) bad L =
        (7 / 5 : ℚ) ^ (L.countP bad) * (5 / 7 : ℚ) ^ (L.countP fun a => !bad a) := by
    intro L
    induction L with
    | nil => simp [chernoffProd]
    | cons a rest ih =>
        simp only [chernoffProd, List.countP_cons, ih]
        cases ha : bad a <;> simp only [ha, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
          Bool.not_true, pow_succ] <;> ring
  have hsum_len : xs.countP bad + xs.countP (fun a => !bad a) = xs.length :=
    countP_compl_add bad (fun a => !bad a) (fun a => (Bool.not_not (bad a)).symm) xs
  set a := xs.countP bad
  set b := xs.countP (fun a => !bad a)
  have hba : b ≤ a := by omega
  rw [hpow]
  have hsplit : (7 / 5 : ℚ) ^ a = (7 / 5 : ℚ) ^ (a - b) * (7 / 5 : ℚ) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hba]
  rw [hsplit, mul_assoc, ← mul_pow]
  have h75 : (7 / 5 : ℚ) * (5 / 7 : ℚ) = 1 := by norm_num
  rw [h75, one_pow, mul_one]
  exact one_le_pow₀ (by norm_num)

/-- **Randomized Error Amplification (`rSizeDT_one_tenth_le_pow`):**
Amplifying a `(1 / 3)`-error randomized decision tree via `41`-fold majority reduces error to
`≤ 1 / 10` (`RSize^{dt}_{1/10}(f) ≤ RSize^{dt}_{1/3}(f) ^ 41`). Also `RSize^{dt}_{1/3}(f) ≤ RSize^{dt}_{1/10}(f)`. -/
theorem rSizeDT_one_tenth_le_pow {n : ℕ} (f : Assignment n → Bool) :
    rSizeDT f (1 / 10) (by norm_num) ≤ (rSizeDT f (1 / 3) (by norm_num)) ^ 41 ∧
    rSizeDT f (1 / 3) (by norm_num) ≤ rSizeDT f (1 / 10) (by norm_num) := by
  refine ⟨?_, rSizeDT_mono_err f (by norm_num) (by norm_num) (by norm_num)⟩
  obtain ⟨T, hTsize, hTerr⟩ := rSizeDT_spec f (1 / 3) (by norm_num)
  set S := rSizeDT f (1 / 3) (by norm_num)
  change T.size ≤ S at hTsize
  let rep := RatFinDist.repDist 41 T
  let Tamp : RandDT n Bool := rep.map fun ts => majTreesAux ts 0 0
  refine rSizeDT_le_of_hasRandDTSize (by norm_num) ⟨Tamp, ?_, ?_⟩
  · refine Tamp.size_le_of_all (Nat.one_le_pow 41 S (one_le_rSizeDT f _ _)) ?_
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    obtain ⟨hlen, hsupp⟩ := RatFinDist.repDist_mem 41 T e₀ he₀
    have hS : ∀ t ∈ e₀.2, dtLeaves t ≤ S := fun t ht => by
      obtain ⟨e₁, he₁, rfl⟩ := hsupp t ht
      exact (T.dtLeaves_le_size e₁ he₁).trans hTsize
    exact (dtLeaves_majTreesAux_le e₀.2 0 0 S hS).trans (by rw [hlen])
  · intro x
    let bad : QueryDT n Bool → Bool := fun t => decide (t.eval x ≠ f x)
    have hsingle : T.expect (fun t => if bad t then (7 / 5 : ℚ) else 5 / 7) ≤ 33 / 35 := by
      have hid : T.expect (fun t => if bad t then (7 / 5 : ℚ) else 5 / 7) =
          T.expect (fun t => (5 / 7 : ℚ) + (24 / 35 : ℚ) * if bad t then 1 else 0) := by
        congr 1; funext t; cases bad t <;> norm_num
      have hlin : T.expect (fun t => (5 / 7 : ℚ) + (24 / 35 : ℚ) * if bad t then 1 else 0) =
          5 / 7 + (24 / 35 : ℚ) * T.prob bad := by
        dsimp only [RatFinDist.prob, RatFinDist.expect]
        have haux : ∀ L : List (ℚ × QueryDT n Bool),
            (L.map fun e => e.1 * ((5 / 7 : ℚ) + (24 / 35 : ℚ) * if bad e.2 then 1 else 0)).sum =
            (5 / 7 : ℚ) * (L.map Prod.fst).sum +
              (24 / 35 : ℚ) * (L.map fun e => e.1 * if bad e.2 then 1 else 0).sum := by
          intro L; induction L with
          | nil => simp
          | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [haux T.entries, T.sum_one, mul_one]
      rw [hid, hlin]
      have hx_err : T.prob bad ≤ 1 / 3 := hTerr x
      linarith
    have hprod_exp : rep.expect (chernoffProd (7 / 5) (5 / 7) bad) ≤ (33 / 35 : ℚ) ^ 41 := by
      rw [expect_repDist_chernoffProd]
      have hnn : 0 ≤ T.expect (fun t => if bad t then (7 / 5 : ℚ) else 5 / 7) := by
        have h0 : T.expect (fun _ => 0) ≤ T.expect (fun t => if bad t then (7 / 5 : ℚ) else 5 / 7) :=
          T.expect_le_expect fun t => by split_ifs <;> norm_num
        simpa [T.expect_const] using h0
      exact pow_le_pow_left₀ hnn hsingle 41
    have herr_le : Tamp.errProb f x ≤ rep.expect (chernoffProd (7 / 5) (5 / 7) bad) := by
      have hmap_prob : Tamp.errProb f x =
          rep.prob (fun ts => decide ((majTreesAux ts 0 0).eval x ≠ f x)) := by
        dsimp only [RandDT.errProb, RatFinDist.prob, RatFinDist.expect, Tamp, RatFinDist.map]
        rw [List.map_map]
        rfl
      rw [hmap_prob]
      have hrep_ok : ∀ e ∈ rep.entries, e.2.length = 41 := fun e he =>
        (RatFinDist.repDist_mem 41 T e he).1
      dsimp only [RatFinDist.prob, RatFinDist.expect]
      have haux : ∀ L : List (ℚ × List (QueryDT n Bool)),
          (∀ e ∈ L, 0 ≤ e.1 ∧ e.2.length = 41) →
          (L.map fun e => e.1 * if decide ((majTreesAux e.2 0 0).eval x ≠ f x) then 1 else 0).sum ≤
            (L.map fun e => e.1 * chernoffProd (7 / 5) (5 / 7) bad e.2).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons e es ih =>
            simp only [List.map_cons, List.sum_cons]
            have he_ok := hL e List.mem_cons_self
            have h1 : e.1 * (if decide ((majTreesAux e.2 0 0).eval x ≠ f x) then (1 : ℚ) else 0) ≤
                e.1 * chernoffProd (7 / 5) (5 / 7) bad e.2 := by
              refine mul_le_mul_of_nonneg_left ?_ he_ok.1
              by_cases herr : (majTreesAux e.2 0 0).eval x ≠ f x
              · simp only [decide_eq_true herr, ↓reduceIte]
                have hge1 : e.2.length ≤ 2 * e.2.countP bad := by
                  have hm := majTreesAux_eval e.2 0 0 x
                  have hsame : e.2.countP bad +
                      e.2.countP (fun t => decide (t.eval x = f x)) = e.2.length :=
                    countP_compl_add bad _ (fun t => by
                      dsimp only [bad]; cases t.eval x <;> cases f x <;> rfl) e.2
                  rw [hm] at herr
                  cases hfx : f x
                  · rw [hfx] at herr
                    have hle : e.2.countP (fun t => !t.eval x) ≤
                        e.2.countP (fun t => t.eval x) := by
                      by_contra hlt
                      exact herr (decide_eq_false (by omega))
                    have hbd1 : e.2.countP (fun t => t.eval x) = e.2.countP bad :=
                      List.countP_congr fun t _ => by
                        dsimp only [bad]; cases t.eval x <;> simp [hfx]
                    have hbd2 : e.2.countP (fun t => !t.eval x) =
                        e.2.countP (fun t => decide (t.eval x = f x)) :=
                      List.countP_congr fun t _ => by
                        cases t.eval x <;> simp [hfx]
                    omega
                  · rw [hfx] at herr
                    have hlt : e.2.countP (fun t => t.eval x) <
                        e.2.countP (fun t => !t.eval x) := by
                      by_contra hle
                      exact herr (decide_eq_true (by omega))
                    have hbd1 : e.2.countP (fun t => !t.eval x) = e.2.countP bad :=
                      List.countP_congr fun t _ => by
                        dsimp only [bad]; cases t.eval x <;> simp [hfx]
                    have hbd2 : e.2.countP (fun t => t.eval x) =
                        e.2.countP (fun t => decide (t.eval x = f x)) :=
                      List.countP_congr fun t _ => by
                        cases t.eval x <;> simp [hfx]
                    omega
                exact chernoffProd_ge_one_of_countP bad e.2 hge1
              · simp only [decide_eq_false herr, Bool.false_eq_true, ↓reduceIte]
                exact chernoffProd_nonneg (by norm_num) (by norm_num) bad e.2
            exact add_le_add h1 (ih fun u hu => hL u (List.mem_cons_of_mem e hu))
      exact haux rep.entries fun e he => ⟨rep.nonneg e he, hrep_ok e he⟩
    have hnum : (33 / 35 : ℚ) ^ 41 ≤ 1 / 10 := by norm_num
    exact herr_le.trans (hprod_exp.trans hnum)

private theorem clog_two_le_two_mul_logb (m : ℕ) (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
  have hc_pos : 1 ≤ Nat.clog 2 m := (Nat.clog_pos (by decide) (by omega))
  have hpow_lt : (2 ^ (Nat.clog 2 m - 1) : ℕ) < m := by
    by_contra hge
    have hle : m ≤ 2 ^ (Nat.clog 2 m - 1) := by omega
    have hcl := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
    omega
  have hpow_ltR : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by exact_mod_cast hpow_lt
  have hlog_gt : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) := by
    have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_ltR
    simpa [Real.logb_pow] using this
  have hge1 : 1 ≤ Real.logb 2 (m : ℝ) := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hm2
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
  have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
    rw [Nat.cast_sub hc_pos, Nat.cast_one]
  linarith

/-- **Theorem 3.1 (Main Decision-Tree Size Simulation Theorem, `thm_3_1_coverNum_and_dSizeDT`):**
For every Boolean function `f : {0, 1}^n → Bool`, letting `S = rSizeDT f (1 / 3)`:
1. `N(f) ≤ 2 ^ (13 · ⌈log₂ S⌉² · ⌈log₂(max 2 n)⌉)` and
   `log₂ N(f) ≤ 104 · (log₂ S)² · log₂(max 2 n)`;
2. `DSize^{dt}(f) ≤ 2 ^ (784 · ⌈log₂ S⌉⁴ · ⌈log₂(max 2 n)⌉³)` and
   `log₂ DSize^{dt}(f) ≤ 100352 · (log₂ S)⁴ · (log₂(max 2 n))³`. -/
theorem thm_3_1_coverNum_and_dSizeDT {n : ℕ} (f : Assignment n → Bool) :
    let S := rSizeDT f (1 / 3) (by norm_num)
    let Ls := Nat.clog 2 S
    let Ln := Nat.clog 2 (max 2 n)
    coverNum f ≤ 2 ^ (13 * Ls ^ 2 * Ln) ∧
    dSizeDT f ≤ 2 ^ (784 * Ls ^ 4 * Ln ^ 3) ∧
    Real.logb 2 (coverNum f : ℝ) ≤ 104 * (Real.logb 2 (S : ℝ)) ^ 2 * Real.logb 2 ((max 2 n : ℕ) : ℝ) ∧
    Real.logb 2 (dSizeDT f : ℝ) ≤
      100352 * (Real.logb 2 (S : ℝ)) ^ 4 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 := by
  intro S Ls Ln
  have hS1 := one_le_rSizeDT f (1 / 3) (by norm_num)
  by_cases hS_one : S = 1
  · have hconst := const_of_rSizeDT_eq_one (by norm_num) (by norm_num) hS_one
    have hcov1 : coverNum f = 1 := coverNum_eq_one_of_const f hconst
    have hd1 : dSizeDT f = 1 := dSizeDT_eq_one_of_const hconst
    have hLs0 : Ls = 0 := by simp [Ls, hS_one]
    rw [hcov1, hd1, hLs0]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · simp [hS_one]
    · simp [hS_one]
  · have hS2 : 2 ≤ S := by omega
    have hn1 : 1 ≤ n := one_le_dim_of_two_le_rSizeDT (by norm_num) (by norm_num) hS2
    have hLs_pos : 1 ≤ Ls := Nat.clog_pos (by decide) (by omega)
    have hLn_pos : 1 ≤ Ln := Nat.clog_pos (by decide) (by omega : 1 < max 2 n)
    have hS_pow : S ≤ 2 ^ Ls := Nat.le_pow_clog (by decide) S
    have hn_pow : n ≤ 2 ^ Ln := (le_max_right 2 n).trans (Nat.le_pow_clog (by decide) (max 2 n))
    have hn1_pow : n + 1 ≤ 2 ^ (2 * Ln) := by
      have h1 : n + 1 ≤ 2 * max 2 n := by omega
      have h2 : 2 * max 2 n ≤ 2 * 2 ^ Ln := Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)
      have h3 : 2 * 2 ^ Ln = 2 ^ (Ln + 1) := by rw [pow_succ']
      have h4 : 2 ^ (Ln + 1) ≤ 2 ^ (2 * Ln) := Nat.pow_le_pow_right (by decide) (by omega)
      exact h1.trans (h2.trans (h3.trans_le h4))
    have h32 := (lem_3_2_blockNumber_le f).2
    change blockNumber f ≤ 2 * S ^ (2 * Nat.clog 2 (max 1 n) + 2) at h32
    have hℓ1 : 2 * Nat.clog 2 (max 1 n) + 2 ≤ 4 * Ln := by
      have hmn : Nat.clog 2 (max 1 n) ≤ Ln := Nat.clog_mono_right 2 (by omega)
      omega
    have hbs_pow : blockNumber f ≤ 2 ^ (4 * Ls * Ln + 1) := by
      have h1 : S ^ (2 * Nat.clog 2 (max 1 n) + 2) ≤ S ^ (4 * Ln) :=
        Nat.pow_le_pow_right (by omega) hℓ1
      have h2 : S ^ (4 * Ln) ≤ (2 ^ Ls) ^ (4 * Ln) := Nat.pow_le_pow_left hS_pow (4 * Ln)
      rw [← pow_mul] at h2
      have h3 : 2 * 2 ^ (Ls * (4 * Ln)) = 2 ^ (4 * Ls * Ln + 1) := by
        rw [pow_succ']; ring_nf
      calc blockNumber f ≤ 2 * S ^ (2 * Nat.clog 2 (max 1 n) + 2) := h32
        _ ≤ 2 * S ^ (4 * Ln) := Nat.mul_le_mul_left 2 h1
        _ ≤ 2 * 2 ^ (Ls * (4 * Ln)) := Nat.mul_le_mul_left 2 h2
        _ = 2 ^ (4 * Ls * Ln + 1) := h3
    have hcov_exp : coverNum f ≤ 2 ^ (13 * Ls ^ 2 * Ln) := by
      rcases Nat.eq_zero_or_pos (blockNumber f) with hb0 | hb1
      · have hc1 := (lem_3_3_coverNum_le f).1 hb0
        rw [hc1]; exact Nat.one_le_pow _ _ (by decide)
      · have h33 := (lem_3_3_coverNum_le f).2 hb1
        change coverNum f ≤ n * S ^ (2 * Nat.clog 2 (blockNumber f) + 2) at h33
        have hc_bs : Nat.clog 2 (blockNumber f) ≤ 4 * Ls * Ln + 1 :=
          (Nat.clog_le_iff_le_pow (by decide)).mpr hbs_pow
        have hℓ2 : 2 * Nat.clog 2 (blockNumber f) + 2 ≤ 12 * Ls * Ln := by
          have h1 : 1 ≤ Ls * Ln := Nat.mul_pos hLs_pos hLn_pos
          nlinarith [hc_bs, h1]
        calc coverNum f
            ≤ n * S ^ (2 * Nat.clog 2 (blockNumber f) + 2) := h33
          _ ≤ 2 ^ Ln * S ^ (12 * Ls * Ln) :=
              Nat.mul_le_mul hn_pow (Nat.pow_le_pow_right (by omega) hℓ2)
          _ ≤ 2 ^ Ln * (2 ^ Ls) ^ (12 * Ls * Ln) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS_pow _)
          _ = 2 ^ (Ln + 12 * Ls ^ 2 * Ln) := by rw [← pow_mul, ← pow_add]; ring_nf
          _ ≤ 2 ^ (13 * Ls ^ 2 * Ln) := by
              refine Nat.pow_le_pow_right (by decide) ?_
              have h1 : 1 ≤ Ls ^ 2 := Nat.one_le_pow 2 Ls hLs_pos
              nlinarith
    have hlogN_le : Nat.log 2 (coverNum f) + 1 ≤ 14 * Ls ^ 2 * Ln := by
      have h1 : Nat.log 2 (coverNum f) ≤ 13 * Ls ^ 2 * Ln := by
        have hle := Nat.log_mono_right (b := 2) hcov_exp
        simpa [Nat.log_pow (by decide : 1 < 2)] using hle
      have h2 : 1 ≤ Ls ^ 2 * Ln := Nat.mul_pos (Nat.one_le_pow 2 Ls hLs_pos) hLn_pos
      nlinarith
    have hds_exp : dSizeDT f ≤ 2 ^ (784 * Ls ^ 4 * Ln ^ 3) := by
      have h29 := (thm_2_9_ehrenfeucht_haussler f).choose_spec.2.2.2
      have h1 : (n + 1) ^ (2 * (Nat.log 2 (coverNum f) + 1) ^ 2) ≤
          (2 ^ (2 * Ln)) ^ (2 * (14 * Ls ^ 2 * Ln) ^ 2) :=
        (Nat.pow_le_pow_left hn1_pow _).trans
          (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide))
            (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hlogN_le 2)))
      have heq : (2 ^ (2 * Ln)) ^ (2 * (14 * Ls ^ 2 * Ln) ^ 2) = 2 ^ (784 * Ls ^ 4 * Ln ^ 3) := by
        rw [← pow_mul]; congr 1; ring
      exact h29.trans (h1.trans_eq heq)
    have hLsR := clog_two_le_two_mul_logb S hS2
    have hLnR := clog_two_le_two_mul_logb (max 2 n) (le_max_left 2 n)
    have hLsR_nn : 0 ≤ Real.logb 2 (S : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ S))
    have hLnR_nn : 0 ≤ Real.logb 2 ((max 2 n : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ max 2 n))
    have hcov_pos : (0 : ℝ) < (coverNum f : ℝ) := by exact_mod_cast one_le_coverNum f
    have hds_pos : (0 : ℝ) < (dSizeDT f : ℝ) := by exact_mod_cast one_le_dSizeDT f
    have hlogbN : Real.logb 2 (coverNum f : ℝ) ≤ (13 * Ls ^ 2 * Ln : ℕ) := by
      have hleR : (coverNum f : ℝ) ≤ (2 : ℝ) ^ (13 * Ls ^ 2 * Ln) := by exact_mod_cast hcov_exp
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcov_pos hleR
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlog
    have hlogbD : Real.logb 2 (dSizeDT f : ℝ) ≤ (784 * Ls ^ 4 * Ln ^ 3 : ℕ) := by
      have hleR : (dSizeDT f : ℝ) ≤ (2 : ℝ) ^ (784 * Ls ^ 4 * Ln ^ 3) := by exact_mod_cast hds_exp
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hds_pos hleR
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlog
    refine ⟨hcov_exp, hds_exp, ?_, ?_⟩
    · have hcast : ((13 * Ls ^ 2 * Ln : ℕ) : ℝ) = 13 * (Ls : ℝ) ^ 2 * (Ln : ℝ) := by
        push_cast; ring
      have hsq : (Ls : ℝ) ^ 2 ≤ (2 * Real.logb 2 (S : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg Ls) hLsR 2
      have hmul : 13 * (Ls : ℝ) ^ 2 * (Ln : ℝ) ≤
          13 * (2 * Real.logb 2 (S : ℝ)) ^ 2 * (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hLnR
          (Nat.cast_nonneg Ln) (by positivity)
      have hEq : 13 * (2 * Real.logb 2 (S : ℝ)) ^ 2 * (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) =
          104 * (Real.logb 2 (S : ℝ)) ^ 2 * Real.logb 2 ((max 2 n : ℕ) : ℝ) := by ring
      exact hlogbN.trans (hcast ▸ hmul.trans_eq hEq)
    · have hcast : ((784 * Ls ^ 4 * Ln ^ 3 : ℕ) : ℝ) = 784 * (Ls : ℝ) ^ 4 * (Ln : ℝ) ^ 3 := by
        push_cast; ring
      have h4 : (Ls : ℝ) ^ 4 ≤ (2 * Real.logb 2 (S : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg Ls) hLsR 4
      have h3 : (Ln : ℝ) ^ 3 ≤ (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg Ln) hLnR 3
      have hmul : 784 * (Ls : ℝ) ^ 4 * (Ln : ℝ) ^ 3 ≤
          784 * (2 * Real.logb 2 (S : ℝ)) ^ 4 * (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) h3
          (by positivity) (by positivity)
      have hEq : 784 * (2 * Real.logb 2 (S : ℝ)) ^ 4 * (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 =
          100352 * (Real.logb 2 (S : ℝ)) ^ 4 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 := by ring
      exact hlogbD.trans (hcast ▸ hmul.trans_eq hEq)

/-! ## Section 2: Improved Bounds for Monotone Boolean Functions (`Theorem 3.4`) -/

/-- Boolean monotonicity predicate on `Assignment n → Bool`. -/
def IsMonotoneBool {n : ℕ} (f : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true

/-- For every non-constant monotone function `f`, every minimal sensitive block at `0^n` yields a
`1`-monochromatic subcube and every minimal sensitive block at `1^n` yields a `0`-monochromatic
subcube, proving `N(f) ≤ N₁(f) + N₀(f) ≤ 2 · #bs(f)`. -/
theorem monotone_coverNum_le_two_mul_blockNumber {n : ℕ} {f : Assignment n → Bool}
    (hmono : IsMonotoneBool f) (hnc : ∃ x y : Assignment n, f x ≠ f y) :
    coverNum1 f ≤ blockNumberAt f (assignZero n) ∧
    coverNum0 f ≤ blockNumberAt f (assignOne n) ∧
    coverNum f ≤ 2 * blockNumber f := by
  classical
  have hf0 : f (assignZero n) = false := by
    by_contra h
    have hf0t : f (assignZero n) = true := by cases hf : f (assignZero n) <;> simp_all
    obtain ⟨x, y, hxy⟩ := hnc
    have hx : f x = true := hmono (assignZero n) x (fun i hi => by cases hi) hf0t
    have hy : f y = true := hmono (assignZero n) y (fun i hi => by cases hi) hf0t
    exact hxy (hx.trans hy.symm)
  have hf1 : f (assignOne n) = true := by
    by_contra h
    have hf1f : f (assignOne n) = false := Bool.eq_false_iff.mpr h
    obtain ⟨x, y, hxy⟩ := hnc
    have hx : f x = false := by
      by_contra hxt
      have hx1 : f x = true := by cases hf : f x <;> simp_all
      have := hmono x (assignOne n) (fun _ _ => rfl) hx1
      rw [hf1f] at this; cases this
    have hy : f y = false := by
      by_contra hyt
      have hy1 : f y = true := by cases hf : f y <;> simp_all
      have := hmono y (assignOne n) (fun _ _ => rfl) hy1
      rw [hf1f] at this; cases this
    exact hxy (hx.trans hy.symm)
  let C1 : List (BoolSubcube n) := (minSensBlocks f (assignZero n)).toList.map fun B =>
    ⟨B, fun _ => true⟩
  let C0 : List (BoolSubcube n) := (minSensBlocks f (assignOne n)).toList.map fun B =>
    ⟨B, fun _ => false⟩
  have hC1 : IsSubcubeCover true f C1 := by
    refine ⟨fun c hc x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hc
      have hsens : f (flipBlock (assignZero n) B) ≠ f (assignZero n) :=
        ((mem_minSensBlocks f (assignZero n) B).mp (Finset.mem_toList.mp hB)).1
      rw [hf0] at hsens
      have hfB : f (flipBlock (assignZero n) B) = true := by
        cases h : f (flipBlock (assignZero n) B) <;> simp_all
      refine hmono (flipBlock (assignZero n) B) x (fun i hi => ?_) hfB
      dsimp only [flipBlock, assignZero] at hi
      by_cases hiB : i ∈ B
      · exact (BoolSubcube.mem_iff _ x).mp hx i hiB
      · simp [hiB] at hi
    · let S : Finset (Fin n) := Finset.univ.filter fun i => x i = true
      have hflip : flipBlock (assignZero n) S = x := by
        funext i; dsimp only [flipBlock, assignZero, S]
        by_cases hxi : x i = true <;> simp [hxi]
      have hsens : IsSensBlock f (assignZero n) S := by
        dsimp only [IsSensBlock]; rw [hflip, hf0, hx]; decide
      obtain ⟨B, hB, hBS⟩ := exists_minSensBlock_subset hsens
      refine ⟨⟨B, fun _ => true⟩, List.mem_map.mpr ⟨B, Finset.mem_toList.mpr hB, rfl⟩, ?_⟩
      exact (BoolSubcube.mem_iff _ x).mpr fun i hi => (Finset.mem_filter.mp (hBS hi)).2
  have hC0 : IsSubcubeCover false f C0 := by
    refine ⟨fun c hc x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hc
      have hsens : f (flipBlock (assignOne n) B) ≠ f (assignOne n) :=
        ((mem_minSensBlocks f (assignOne n) B).mp (Finset.mem_toList.mp hB)).1
      rw [hf1] at hsens
      have hfB : f (flipBlock (assignOne n) B) = false := Bool.eq_false_iff.mpr hsens
      by_contra hxt
      have hxt' : f x = true := by cases h : f x <;> simp_all
      have hle : ∀ i : Fin n, x i = true → flipBlock (assignOne n) B i = true := fun i hi => by
        dsimp only [flipBlock, assignOne]
        by_cases hiB : i ∈ B
        · have := (BoolSubcube.mem_iff _ x).mp hx i hiB; rw [hi] at this; cases this
        · simp [hiB]
      have h1 := hmono x (flipBlock (assignOne n) B) hle hxt'
      rw [hfB] at h1; cases h1
    · let S : Finset (Fin n) := Finset.univ.filter fun i => x i = false
      have hflip : flipBlock (assignOne n) S = x := by
        funext i; dsimp only [flipBlock, assignOne, S]
        cases hxi : x i <;> simp [hxi]
      have hsens : IsSensBlock f (assignOne n) S := by
        dsimp only [IsSensBlock]; rw [hflip, hf1, hx]; decide
      obtain ⟨B, hB, hBS⟩ := exists_minSensBlock_subset hsens
      refine ⟨⟨B, fun _ => false⟩, List.mem_map.mpr ⟨B, Finset.mem_toList.mpr hB, rfl⟩, ?_⟩
      exact (BoolSubcube.mem_iff _ x).mpr fun i hi => (Finset.mem_filter.mp (hBS hi)).2
  have h1 : coverNum1 f ≤ blockNumberAt f (assignZero n) := by
    simpa [C1, List.length_map, Finset.length_toList, blockNumberAt] using coverNum1_le hC1
  have h0 : coverNum0 f ≤ blockNumberAt f (assignOne n) := by
    simpa [C0, List.length_map, Finset.length_toList, blockNumberAt] using coverNum0_le hC0
  have hb0 : blockNumberAt f (assignZero n) ≤ blockNumber f :=
    Finset.le_sup (f := fun z => blockNumberAt f z) (Finset.mem_univ (assignZero n))
  have hb1 : blockNumberAt f (assignOne n) ≤ blockNumber f :=
    Finset.le_sup (f := fun z => blockNumberAt f z) (Finset.mem_univ (assignOne n))
  dsimp only [coverNum]
  exact ⟨h1, h0, by omega⟩

/-- **Theorem 3.4 (Monotone Improvement, `thm_3_4_monotone_dt_size`):**
For every monotone Boolean function `f : {0, 1}^n → Bool`, letting `S = rSizeDT f (1 / 3)`:
1. `N(f) ≤ 2 ^ (5 · ⌈log₂ S⌉ · ⌈log₂(max 2 n)⌉)` and
   `log₂ N(f) ≤ 20 · log₂ S · log₂(max 2 n)`;
2. `DSize^{dt}(f) ≤ 2 ^ (100 · ⌈log₂ S⌉² · ⌈log₂(max 2 n)⌉³)` and
   `log₂ DSize^{dt}(f) ≤ 3200 · (log₂ S)² · (log₂(max 2 n))³`. -/
theorem thm_3_4_monotone_dt_size {n : ℕ} {f : Assignment n → Bool} (hmono : IsMonotoneBool f) :
    let S := rSizeDT f (1 / 3) (by norm_num)
    let Ls := Nat.clog 2 S
    let Ln := Nat.clog 2 (max 2 n)
    coverNum f ≤ 2 ^ (5 * Ls * Ln) ∧
    dSizeDT f ≤ 2 ^ (144 * Ls ^ 2 * Ln ^ 3) ∧
    Real.logb 2 (coverNum f : ℝ) ≤ 20 * Real.logb 2 (S : ℝ) * Real.logb 2 ((max 2 n : ℕ) : ℝ) ∧
    Real.logb 2 (dSizeDT f : ℝ) ≤
      4608 * (Real.logb 2 (S : ℝ)) ^ 2 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 := by
  intro S Ls Ln
  have hS1 := one_le_rSizeDT f (1 / 3) (by norm_num)
  by_cases hS_one : S = 1
  · have hconst := const_of_rSizeDT_eq_one (by norm_num) (by norm_num) hS_one
    have hcov1 : coverNum f = 1 := coverNum_eq_one_of_const f hconst
    have hd1 : dSizeDT f = 1 := dSizeDT_eq_one_of_const hconst
    have hLs0 : Ls = 0 := by simp [Ls, hS_one]
    rw [hcov1, hd1, hLs0]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · simp [hS_one]
    · simp [hS_one]
  · have hS2 : 2 ≤ S := by omega
    have hn1 : 1 ≤ n := one_le_dim_of_two_le_rSizeDT (by norm_num) (by norm_num) hS2
    have hLs_pos : 1 ≤ Ls := Nat.clog_pos (by decide) (by omega)
    have hLn_pos : 1 ≤ Ln := Nat.clog_pos (by decide) (by omega : 1 < max 2 n)
    have hS_pow : S ≤ 2 ^ Ls := Nat.le_pow_clog (by decide) S
    have hn1_pow : n + 1 ≤ 2 ^ (2 * Ln) := by
      have h1 : n + 1 ≤ 2 * max 2 n := by omega
      have h2 : 2 * max 2 n ≤ 2 * 2 ^ Ln := Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)
      have h3 : 2 * 2 ^ Ln = 2 ^ (Ln + 1) := by rw [pow_succ']
      have h4 : 2 ^ (Ln + 1) ≤ 2 ^ (2 * Ln) := Nat.pow_le_pow_right (by decide) (by omega)
      exact h1.trans (h2.trans (h3.trans_le h4))
    have hnc : ∃ x y : Assignment n, f x ≠ f y := by
      by_contra hall
      push Not at hall
      have := rSizeDT_eq_one_of_const (by norm_num : (0 : ℚ) ≤ 1 / 3) hall
      omega
    have hcov_bs := (monotone_coverNum_le_two_mul_blockNumber hmono hnc).2.2
    have h32 := (lem_3_2_blockNumber_le f).2
    change blockNumber f ≤ 2 * S ^ (2 * Nat.clog 2 (max 1 n) + 2) at h32
    have hℓ1 : 2 * Nat.clog 2 (max 1 n) + 2 ≤ 4 * Ln := by
      have hmn : Nat.clog 2 (max 1 n) ≤ Ln := Nat.clog_mono_right 2 (by omega)
      omega
    have hcov_exp : coverNum f ≤ 2 ^ (5 * Ls * Ln) := by
      have h11 : 1 ≤ Ls * Ln := Nat.mul_pos hLs_pos hLn_pos
      by_cases hn2 : n ≤ 2
      · obtain ⟨hc0, hc1⟩ := coverNum_le_two_pow f
        have h2n : 2 ^ n ≤ 4 := (Nat.pow_le_pow_right (by decide) hn2).trans_eq (by decide)
        have hcn : coverNum f ≤ 8 := by dsimp only [coverNum]; omega
        have h3 : 3 ≤ 5 * Ls * Ln := by nlinarith
        exact hcn.trans ((by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide : 0 < 2) h3))
      · have hLn2 : 2 ≤ Ln := by
          by_contra hlt
          have hle1 : Ln ≤ 1 := by omega
          have hmp := (Nat.le_pow_clog (by decide : 1 < 2) (max 2 n)).trans
            (Nat.pow_le_pow_right (by decide : 0 < 2) hle1)
          omega
        have h2L : 2 ≤ Ls * Ln := by
          calc 2 = 1 * 2 := by ring
            _ ≤ Ls * Ln := Nat.mul_le_mul hLs_pos hLn2
        have h1 : S ^ (2 * Nat.clog 2 (max 1 n) + 2) ≤ S ^ (4 * Ln) :=
          Nat.pow_le_pow_right (by omega) hℓ1
        have h2 : S ^ (4 * Ln) ≤ (2 ^ Ls) ^ (4 * Ln) := Nat.pow_le_pow_left hS_pow (4 * Ln)
        rw [← pow_mul] at h2
        calc coverNum f
            ≤ 2 * blockNumber f := hcov_bs
          _ ≤ 2 * (2 * S ^ (2 * Nat.clog 2 (max 1 n) + 2)) := Nat.mul_le_mul_left 2 h32
          _ ≤ 4 * 2 ^ (Ls * (4 * Ln)) := by
              have := Nat.mul_le_mul_left 4 (h1.trans h2); omega
          _ = 2 ^ (4 * Ls * Ln + 2) := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; ring_nf
          _ ≤ 2 ^ (5 * Ls * Ln) := by
              refine Nat.pow_le_pow_right (by decide) ?_
              have hexp : 4 * Ls * Ln + 2 ≤ 5 * Ls * Ln := by
                have ha : 4 * Ls * Ln = 4 * (Ls * Ln) := by ring
                have hb : 5 * Ls * Ln = 5 * (Ls * Ln) := by ring
                rw [ha, hb]; omega
              exact hexp
    have hlogN_le : Nat.log 2 (coverNum f) + 1 ≤ 6 * Ls * Ln := by
      have h1 : Nat.log 2 (coverNum f) ≤ 5 * Ls * Ln := by
        simpa [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hcov_exp
      have h11 : 1 ≤ Ls * Ln := Nat.mul_pos hLs_pos hLn_pos
      nlinarith
    have hds_exp : dSizeDT f ≤ 2 ^ (144 * Ls ^ 2 * Ln ^ 3) := by
      have h29 := (thm_2_9_ehrenfeucht_haussler f).choose_spec.2.2.2
      have h1 : (n + 1) ^ (2 * (Nat.log 2 (coverNum f) + 1) ^ 2) ≤
          (2 ^ (2 * Ln)) ^ (2 * (6 * Ls * Ln) ^ 2) :=
        (Nat.pow_le_pow_left hn1_pow _).trans
          (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide))
            (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hlogN_le 2)))
      have heq : (2 ^ (2 * Ln)) ^ (2 * (6 * Ls * Ln) ^ 2) = 2 ^ (144 * Ls ^ 2 * Ln ^ 3) := by
        rw [← pow_mul]; congr 1; ring
      exact h29.trans (h1.trans_eq heq)
    have hLsR := clog_two_le_two_mul_logb S hS2
    have hLnR := clog_two_le_two_mul_logb (max 2 n) (le_max_left 2 n)
    have hLsR_nn : 0 ≤ Real.logb 2 (S : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ S))
    have hcov_pos : (0 : ℝ) < (coverNum f : ℝ) := by exact_mod_cast one_le_coverNum f
    have hds_pos : (0 : ℝ) < (dSizeDT f : ℝ) := by exact_mod_cast one_le_dSizeDT f
    have hlogbN : Real.logb 2 (coverNum f : ℝ) ≤ (5 * Ls * Ln : ℕ) := by
      have hleR : (coverNum f : ℝ) ≤ (2 : ℝ) ^ (5 * Ls * Ln) := by exact_mod_cast hcov_exp
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcov_pos hleR
    have hlogbD : Real.logb 2 (dSizeDT f : ℝ) ≤ (144 * Ls ^ 2 * Ln ^ 3 : ℕ) := by
      have hleR : (dSizeDT f : ℝ) ≤ (2 : ℝ) ^ (144 * Ls ^ 2 * Ln ^ 3) := by exact_mod_cast hds_exp
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hds_pos hleR
    refine ⟨hcov_exp, hds_exp, ?_, ?_⟩
    · have hcast : ((5 * Ls * Ln : ℕ) : ℝ) = 5 * (Ls : ℝ) * (Ln : ℝ) := by push_cast; ring
      have hmul : 5 * (Ls : ℝ) * (Ln : ℝ) ≤
          5 * (2 * Real.logb 2 (S : ℝ)) * (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLsR (by norm_num)) hLnR
          (Nat.cast_nonneg Ln) (by positivity)
      have hEq : 5 * (2 * Real.logb 2 (S : ℝ)) * (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) =
          20 * Real.logb 2 (S : ℝ) * Real.logb 2 ((max 2 n : ℕ) : ℝ) := by ring
      exact hlogbN.trans (hcast ▸ hmul.trans_eq hEq)
    · have hcast : ((144 * Ls ^ 2 * Ln ^ 3 : ℕ) : ℝ) = 144 * (Ls : ℝ) ^ 2 * (Ln : ℝ) ^ 3 := by
        push_cast; ring
      have h2 : (Ls : ℝ) ^ 2 ≤ (2 * Real.logb 2 (S : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg Ls) hLsR 2
      have h3 : (Ln : ℝ) ^ 3 ≤ (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg Ln) hLnR 3
      have hmul : 144 * (Ls : ℝ) ^ 2 * (Ln : ℝ) ^ 3 ≤
          144 * (2 * Real.logb 2 (S : ℝ)) ^ 2 * (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3
          (by positivity) (by positivity)
      have hEq : 144 * (2 * Real.logb 2 (S : ℝ)) ^ 2 * (2 * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 =
          4608 * (Real.logb 2 (S : ℝ)) ^ 2 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3 := by ring
      exact hlogbD.trans (hcast ▸ hmul.trans_eq hEq)

/-! ## Section 3: `(∧, ∨)`-Decision Trees, Repaired Lemmas 4.3–4.4, Lemma 4.2, & Theorem 4.1 -/

/-- Query type for `(∧, ∨)`-decision trees: conjunction (`AND_S`) or disjunction (`OR_S`) over a
coordinate subset `S ⊆ Fin n`. -/
inductive AndOrQuery (n : ℕ) where
  -- Conjunction query `⋀_{i ∈ S} x_i`.
  | andQ (S : Finset (Fin n))
  -- Disjunction query `⋁_{i ∈ S} x_i`.
  | orQ (S : Finset (Fin n))

/-- Evaluation of an `AndOrQuery` on an assignment `x`. -/
def AndOrQuery.eval {n : ℕ} (q : AndOrQuery n) (x : Assignment n) : Bool :=
  match q with
  | .andQ S => decide (∀ i ∈ S, x i = true)
  | .orQ S => decide (∃ i ∈ S, x i = true)

/-- `(∧, ∨)`-decision tree computing a value of type `α` on `Assignment n`. -/
inductive AndOrDT (n : ℕ) (α : Type) where
  -- Leaf outputting `val : α`.
  | leaf (val : α)
  -- Internal node querying `q : AndOrQuery n` and branching on its Boolean answer.
  | branch (q : AndOrQuery n) (k : Bool → AndOrDT n α)

/-- Evaluation of an `AndOrDT` on an input `x : Assignment n`. -/
def AndOrDT.eval {n : ℕ} {α : Type} : AndOrDT n α → Assignment n → α
  | .leaf a, _ => a
  | .branch q k, x => (k (q.eval x)).eval x

/-- Worst-case query depth of an `AndOrDT`. -/
def AndOrDT.depth {n : ℕ} {α : Type} : AndOrDT n α → ℕ
  | .leaf _ => 0
  | .branch _ k => max ((k false).depth) ((k true).depth) + 1

/-- Predicate `HasAndOrDTDepth f d`: `f` has a deterministic `(∧, ∨)`-DT of depth at most `d`. -/
def HasAndOrDTDepth {n : ℕ} {α : Type} (f : Assignment n → α) (d : ℕ) : Prop :=
  ∃ u : AndOrDT n α, u.depth ≤ d ∧ ∀ x : Assignment n, u.eval x = f x

/-- Compile any `QueryDT` directly into a naive `AndOrDT` of the same depth using singleton
conjunction queries `⋀ {v}`. -/
def queryDTToNaiveAndOrDT {n : ℕ} {α : Type} : QueryDT n α → AndOrDT n α
  | .leaf a => .leaf a
  | .branch v k => .branch (.andQ {v}) fun b => queryDTToNaiveAndOrDT (k b)

/-- `queryDTToNaiveAndOrDT` preserves evaluation identically. -/
theorem queryDTToNaiveAndOrDT_eval {n : ℕ} {α : Type} (t : QueryDT n α) (x : Assignment n) :
    (queryDTToNaiveAndOrDT t).eval x = t.eval x := by
  induction t with
  | leaf _ => rfl
  | branch v k ih =>
      have hq : (AndOrQuery.andQ {v}).eval x = x v := by
        dsimp only [AndOrQuery.eval]
        cases hx : x v <;> simp [hx]
      dsimp only [queryDTToNaiveAndOrDT, AndOrDT.eval, PNP.QueryTFNP.QueryDT.eval]
      rw [hq, ih (x v)]

/-- Deterministic `(∧, ∨)`-decision tree depth complexity `D^{(∧,∨)-dt}(f)`. -/
noncomputable def dAndOrDT {n : ℕ} (f : Assignment n → Bool) : ℕ :=
  @Nat.find (fun d => HasAndOrDTDepth f d) (Classical.decPred _)
    (let t := PNP.DeterministicQueryLiftingCore.fullQueryDT f
     let hc := (PNP.DeterministicQueryLiftingCore.fullQueryDT_spec f).2
     ⟨(queryDTToNaiveAndOrDT t).depth, queryDTToNaiveAndOrDT t, le_refl _,
       fun x => (queryDTToNaiveAndOrDT_eval t x).trans (hc x)⟩)

/-- Witness extraction for `dAndOrDT f`. -/
theorem dAndOrDT_spec {n : ℕ} (f : Assignment n → Bool) :
    HasAndOrDTDepth f (dAndOrDT f) :=
  @Nat.find_spec (fun d => HasAndOrDTDepth f d) (Classical.decPred _) _

/-- Upper bound criterion for `dAndOrDT f`. -/
theorem dAndOrDT_le_of_hasAndOrDTDepth {n : ℕ} {f : Assignment n → Bool} {d : ℕ}
    (h : HasAndOrDTDepth f d) : dAndOrDT f ≤ d :=
  @Nat.find_min' (fun k => HasAndOrDTDepth f k) (Classical.decPred _) _ d h

/-- Randomized `(∧, ∨)`-decision tree (`RatFinDist (AndOrDT n Bool)`). -/
abbrev RandAndOrDT (n : ℕ) (α : Type) := RatFinDist (AndOrDT n α)

/-- Maximum depth of any deterministic tree in `T.entries`. -/
def RandAndOrDT.depth {n : ℕ} {α : Type} (T : RandAndOrDT n α) : ℕ :=
  T.entries.foldr (fun e acc => max e.2.depth acc) 0

/-- Every tree in `T.entries` has `e.2.depth ≤ T.depth`. -/
theorem RandAndOrDT.depth_le {n : ℕ} {α : Type} (T : RandAndOrDT n α) :
    ∀ e ∈ T.entries, e.2.depth ≤ T.depth := by
  dsimp only [RandAndOrDT.depth]
  induction T.entries with
  | nil => intro _ h; cases h
  | cons a rest ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact (ih e hrest).trans (Nat.le_max_right _ _)

/-- Upper bound criterion for `RandAndOrDT.depth`. -/
theorem RandAndOrDT.depth_le_of_all {n : ℕ} {α : Type} (T : RandAndOrDT n α) {d : ℕ}
    (h : ∀ e ∈ T.entries, e.2.depth ≤ d) : T.depth ≤ d := by
  dsimp only [RandAndOrDT.depth]
  have haux : ∀ L : List (ℚ × AndOrDT n α), (∀ e ∈ L, e.2.depth ≤ d) →
      L.foldr (fun e acc => max e.2.depth acc) 0 ≤ d := fun L hL => by
    induction L with
    | nil => exact Nat.zero_le _
    | cons a rest ih =>
        simp only [List.foldr_cons]
        exact max_le (hL a List.mem_cons_self) (ih fun e he => hL e (List.mem_cons_of_mem a he))
  exact haux T.entries h

/-- Worst-case error probability of `T : RandAndOrDT n α` against `f` at `x`. -/
noncomputable def RandAndOrDT.errProb {n : ℕ} {α : Type} [DecidableEq α] (T : RandAndOrDT n α)
    (f : Assignment n → α) (x : Assignment n) : ℚ :=
  T.prob fun u => decide (u.eval x ≠ f x)

/-- Predicate `HasRandAndOrDTDepth f ε d`: `f` has an `ε`-error randomized `(∧, ∨)`-DT of
depth at most `d`. -/
def HasRandAndOrDTDepth {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (d : ℕ) : Prop :=
  ∃ T : RandAndOrDT n Bool, T.depth ≤ d ∧ ∀ x : Assignment n, T.errProb f x ≤ ε

/-- Randomized `(∧, ∨)`-decision tree depth complexity `R^{(∧,∨)-dt}_ε(f)`. -/
noncomputable def rAndOrDT {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (hε : 0 ≤ ε) : ℕ :=
  @Nat.find (fun d => HasRandAndOrDTDepth f ε d) (Classical.decPred _)
    (let t := PNP.DeterministicQueryLiftingCore.fullQueryDT f
     let hc := (PNP.DeterministicQueryLiftingCore.fullQueryDT_spec f).2
     let u := queryDTToNaiveAndOrDT t
     ⟨u.depth, ⟨RatFinDist.pure u, by simp [RandAndOrDT.depth, RatFinDist.pure],
       fun x => by
         dsimp only [RandAndOrDT.errProb, RatFinDist.prob, RatFinDist.expect, RatFinDist.pure]
         have hev : u.eval x = f x := (queryDTToNaiveAndOrDT_eval t x).trans (hc x)
         simp [hev]; exact hε⟩⟩)

/-- Witness extraction for `rAndOrDT f ε hε`. -/
theorem rAndOrDT_spec {n : ℕ} (f : Assignment n → Bool) (ε : ℚ) (hε : 0 ≤ ε) :
    HasRandAndOrDTDepth f ε (rAndOrDT f ε hε) :=
  @Nat.find_spec (fun d => HasRandAndOrDTDepth f ε d) (Classical.decPred _) _

/-- Minimality criterion for `rAndOrDT f ε hε`. -/
theorem rAndOrDT_le_of_hasRandAndOrDTDepth {n : ℕ} {f : Assignment n → Bool} {ε : ℚ}
    (hε : 0 ≤ ε) {d : ℕ} (h : HasRandAndOrDTDepth f ε d) : rAndOrDT f ε hε ≤ d :=
  @Nat.find_min' (fun k => HasRandAndOrDTDepth f ε k) (Classical.decPred _) _ d h

/-- Number of internal decision nodes `dtLeaves t - 1`. -/
def internalNodes {n : ℕ} {α : Type} (t : QueryDT n α) : ℕ :=
  dtLeaves t - 1

private theorem internalNodes_branch {n : ℕ} {α : Type} (v : Fin n) (k : Bool → QueryDT n α) :
    internalNodes (.branch v k) = internalNodes (k false) + internalNodes (k true) + 1 := by
  have hF := dtLeaves_pos (k false)
  have hT := dtLeaves_pos (k true)
  dsimp only [internalNodes, dtLeaves]
  omega

-- Extract any leaf value from a `QueryDT` (avoiding `[Inhabited α]`).
private def dtDefaultLeaf {n : ℕ} {α : Type} : QueryDT n α → α
  | .leaf a => a
  | .branch _ k => dtDefaultLeaf (k false)

-- Result of centroid decomposition in repaired Lemma 4.3 (`[CDMRS22-E2]`).
private structure HeavySplit (n : ℕ) (α : Type) where
  s0 : Finset (Fin n)
  s1 : Finset (Fin n)
  var : Fin n
  left : QueryDT n α
  right : QueryDT n α
  rest : QueryDT n α

private def splitHeavyNode {n : ℕ} {α : Type} (thr : ℕ) :
    QueryDT n α → Fin n → α → HeavySplit n α
  | .leaf a, v0, _ => ⟨∅, ∅, v0, .leaf a, .leaf a, .leaf a⟩
  | .branch v k, _, dflt =>
      if thr < internalNodes (k false) then
        let sp := splitHeavyNode thr (k false) v dflt
        ⟨insert v sp.s0, sp.s1, sp.var, sp.left, sp.right,
          .branch v fun b => if b then k true else sp.rest⟩
      else if thr < internalNodes (k true) then
        let sp := splitHeavyNode thr (k true) v dflt
        ⟨sp.s0, insert v sp.s1, sp.var, sp.left, sp.right,
          .branch v fun b => if b then sp.rest else k false⟩
      else
        ⟨∅, ∅, v, k false, k true, .leaf dflt⟩

private theorem splitHeavyNode_spec {n : ℕ} {α : Type} (thr : ℕ) (t : QueryDT n α)
    (v0 : Fin n) (dflt : α) (hthr : thr < internalNodes t) :
    let sp := splitHeavyNode thr t v0 dflt
    internalNodes t = internalNodes sp.rest + internalNodes sp.left + internalNodes sp.right + 1 ∧
    internalNodes sp.left ≤ thr ∧
    internalNodes sp.right ≤ thr ∧
    thr < internalNodes sp.left + internalNodes sp.right + 1 ∧
    ∀ x : Assignment n,
      (if (∀ i ∈ sp.s0, x i = false) ∧ (∀ i ∈ sp.s1, x i = true) then
        if x sp.var then sp.right.eval x else sp.left.eval x
      else sp.rest.eval x) = t.eval x := by
  induction t generalizing v0 with
  | leaf a => dsimp only [internalNodes, dtLeaves] at hthr; omega
  | branch v k ih =>
      by_cases hF : thr < internalNodes (k false)
      · have ihF := ih false v hF
        dsimp only [splitHeavyNode]
        simp only [hF, ↓reduceIte]
        set sp := splitHeavyNode thr (k false) v dflt
        refine ⟨?_, ihF.2.1, ihF.2.2.1, ihF.2.2.2.1, fun x => ?_⟩
        · have hb := internalNodes_branch v k
          have hrb := internalNodes_branch v (fun b => if b then k true else sp.rest)
          simp only [Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true] at hrb
          omega
        · dsimp only [PNP.QueryTFNP.QueryDT.eval]
          cases hxv : x v
          · have hif : ((∀ i ∈ insert v sp.s0, x i = false) ∧ (∀ i ∈ sp.s1, x i = true)) ↔
                ((∀ i ∈ sp.s0, x i = false) ∧ (∀ i ∈ sp.s1, x i = true)) := by
              simp [hxv]
            by_cases hc : (∀ i ∈ sp.s0, x i = false) ∧ (∀ i ∈ sp.s1, x i = true)
            · have hc' : (∀ i ∈ insert v sp.s0, x i = false) ∧ (∀ i ∈ sp.s1, x i = true) :=
                hif.mpr hc
              simpa [hc, hc'] using ihF.2.2.2.2 x
            · have hc' : ¬ ((∀ i ∈ insert v sp.s0, x i = false) ∧ (∀ i ∈ sp.s1, x i = true)) :=
                fun h => hc (hif.mp h)
              have hres := ihF.2.2.2.2 x
              simp only [hc, ↓reduceIte] at hres
              simp only [hc', ↓reduceIte, PNP.QueryTFNP.QueryDT.eval, hxv]
              exact hres
          · have hnot : ¬ ((∀ i ∈ insert v sp.s0, x i = false) ∧ (∀ i ∈ sp.s1, x i = true)) := by
              intro ⟨h0, _⟩
              have := h0 v (Finset.mem_insert_self v sp.s0)
              rw [hxv] at this; cases this
            simp only [hnot, ↓reduceIte, PNP.QueryTFNP.QueryDT.eval, hxv]
      · by_cases hT : thr < internalNodes (k true)
        · have ihT := ih true v hT
          dsimp only [splitHeavyNode]
          simp only [hF, hT, ↓reduceIte]
          set sp := splitHeavyNode thr (k true) v dflt
          refine ⟨?_, ihT.2.1, ihT.2.2.1, ihT.2.2.2.1, fun x => ?_⟩
          · have hb := internalNodes_branch v k
            have hrb := internalNodes_branch v (fun b => if b then sp.rest else k false)
            simp only [Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true] at hrb
            omega
          · dsimp only [PNP.QueryTFNP.QueryDT.eval]
            cases hxv : x v
            · have hnot : ¬ ((∀ i ∈ sp.s0, x i = false) ∧
                  (∀ i ∈ insert v sp.s1, x i = true)) := by
                intro ⟨_, h1⟩
                have := h1 v (Finset.mem_insert_self v sp.s1)
                rw [hxv] at this; cases this
              simp only [hnot, ↓reduceIte, PNP.QueryTFNP.QueryDT.eval, hxv, Bool.false_eq_true]
            · have hif : ((∀ i ∈ sp.s0, x i = false) ∧ (∀ i ∈ insert v sp.s1, x i = true)) ↔
                  ((∀ i ∈ sp.s0, x i = false) ∧ (∀ i ∈ sp.s1, x i = true)) := by
                simp [hxv]
              by_cases hc : (∀ i ∈ sp.s0, x i = false) ∧ (∀ i ∈ sp.s1, x i = true)
              · have hc' : (∀ i ∈ sp.s0, x i = false) ∧
                    (∀ i ∈ insert v sp.s1, x i = true) := hif.mpr hc
                simpa [hc, hc'] using ihT.2.2.2.2 x
              · have hc' : ¬ ((∀ i ∈ sp.s0, x i = false) ∧
                    (∀ i ∈ insert v sp.s1, x i = true)) := fun h => hc (hif.mp h)
                have hres := ihT.2.2.2.2 x
                simp only [hc, ↓reduceIte] at hres
                simp only [hc', ↓reduceIte, PNP.QueryTFNP.QueryDT.eval, hxv]
                exact hres
        · dsimp only [splitHeavyNode]
          simp only [hF, hT, ↓reduceIte]
          have hF' : internalNodes (k false) ≤ thr := by omega
          have hT' : internalNodes (k true) ≤ thr := by omega
          have hb := internalNodes_branch v k
          have hr0 : internalNodes (.leaf dflt : QueryDT n α) = 0 := rfl
          refine ⟨by omega, hF', hT', by omega, fun x => ?_⟩
          simp only [Finset.notMem_empty, false_imp_iff, implies_true, and_self, ↓reduceIte,
            PNP.QueryTFNP.QueryDT.eval]
          cases x v <;> simp

private theorem splitHeavyNode_halves {n : ℕ} {α : Type} (v : Fin n) (k : Bool → QueryDT n α) :
    let t := PNP.QueryTFNP.QueryDT.branch v k
    let m := internalNodes t
    let sp := splitHeavyNode (m / 2) t v (dtDefaultLeaf t)
    internalNodes sp.rest < m ∧ internalNodes sp.left < m ∧ internalNodes sp.right < m ∧
    internalNodes sp.rest ≤ m / 2 ∧ internalNodes sp.left ≤ m / 2 ∧
    internalNodes sp.right ≤ m / 2 := by
  intro t m sp
  have hm_pos : 0 < m := by
    have := internalNodes_branch v k; dsimp only [m, t]; omega
  have hlt : m / 2 < m := Nat.div_lt_self hm_pos (by decide)
  have hsp := splitHeavyNode_spec (m / 2) t v (dtDefaultLeaf t) hlt
  change m = internalNodes sp.rest + internalNodes sp.left + internalNodes sp.right + 1 ∧
    internalNodes sp.left ≤ m / 2 ∧ internalNodes sp.right ≤ m / 2 ∧
    m / 2 < internalNodes sp.left + internalNodes sp.right + 1 ∧ _ at hsp
  have hrest : internalNodes sp.rest ≤ m / 2 := by omega
  exact ⟨by omega, by omega, by omega, hrest, hsp.2.1, hsp.2.2.1⟩

/-- Compile any ordinary `QueryDT` with `L` leaves into an `(∧, ∨)`-DT of depth
`≤ 3 * ⌈log₂ L⌉` (`[CDMRS22-E2]`, internal-node centroid balancing `m = L - 1`). -/
def dtToAndOrDT {n : ℕ} {α : Type} : QueryDT n α → AndOrDT n α
  | .leaf a => .leaf a
  | .branch v k =>
      let t := PNP.QueryTFNP.QueryDT.branch v k
      let sp := splitHeavyNode (internalNodes t / 2) t v (dtDefaultLeaf t)
      .branch (.orQ sp.s0) fun b0 =>
        if b0 then dtToAndOrDT sp.rest
        else .branch (.andQ sp.s1) fun b1 =>
          if b1 then .branch (.andQ {sp.var}) fun b2 =>
            if b2 then dtToAndOrDT sp.right else dtToAndOrDT sp.left
          else dtToAndOrDT sp.rest
termination_by t => internalNodes t
decreasing_by
  · exact (splitHeavyNode_halves v k).1
  · exact (splitHeavyNode_halves v k).2.2.1
  · exact (splitHeavyNode_halves v k).2.1
  · exact (splitHeavyNode_halves v k).1

private theorem clog_two_half_add_one_lt {m : ℕ} (hm : 0 < m) :
    Nat.clog 2 (m / 2 + 1) + 1 ≤ Nat.clog 2 (m + 1) := by
  set c := Nat.clog 2 (m + 1)
  have hc1 : 1 ≤ c := Nat.clog_pos (by decide) (by omega)
  have hpow : m + 1 ≤ 2 ^ c := Nat.le_pow_clog (by decide) (m + 1)
  have h2c : 2 ^ c = 2 * 2 ^ (c - 1) := by rw [← pow_succ', Nat.sub_add_cancel hc1]
  have hle : m / 2 + 1 ≤ 2 ^ (c - 1) := by omega
  have hclog : Nat.clog 2 (m / 2 + 1) ≤ c - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
  omega

private theorem two_pow_three_clog_le_pow_four (L : ℕ) (hL : 1 ≤ L) :
    2 ^ (3 * Nat.clog 2 L) ≤ L ^ 4 := by
  by_cases hL8 : 8 ≤ L
  · have hL2 : 2 ≤ L := by omega
    set c := Nat.clog 2 L
    have hc1 : 1 ≤ c := Nat.clog_pos (by decide) (by omega)
    have hlt : 2 ^ (c - 1) < L := by
      by_contra hge
      have hle : L ≤ 2 ^ (c - 1) := by omega
      have := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
      omega
    have h2c : 2 ^ c ≤ 2 * L := by
      have : 2 ^ c = 2 * 2 ^ (c - 1) := by rw [← pow_succ', Nat.sub_add_cancel hc1]
      omega
    calc 2 ^ (3 * c) = (2 ^ c) ^ 3 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 * L) ^ 3 := Nat.pow_le_pow_left h2c 3
      _ = 8 * L ^ 3 := by ring
      _ ≤ L * L ^ 3 := Nat.mul_le_mul_right (L ^ 3) hL8
      _ = L ^ 4 := by ring
  · have hlt8 : L ≤ 7 := by omega
    interval_cases L <;> decide

/-- Specification of `dtToAndOrDT`: exact functional equivalence and repaired depth bounds
`≤ 3 * ⌈log₂ L⌉`, `2 ^ depth ≤ L ^ 4`, and `depth ≤ 4 * log₂ L` (`[CDMRS22-E2]`). -/
theorem dtToAndOrDT_spec {n : ℕ} {α : Type} (t : QueryDT n α) :
    (∀ x : Assignment n, (dtToAndOrDT t).eval x = t.eval x) ∧
    (dtToAndOrDT t).depth ≤ 3 * Nat.clog 2 (dtLeaves t) ∧
    2 ^ (dtToAndOrDT t).depth ≤ (dtLeaves t) ^ 4 ∧
    ((dtToAndOrDT t).depth : ℝ) ≤ 4 * Real.logb 2 (dtLeaves t : ℝ) := by
  suffices h : ∀ (m : ℕ) (t : QueryDT n α), internalNodes t ≤ m →
      (∀ x : Assignment n, (dtToAndOrDT t).eval x = t.eval x) ∧
      (dtToAndOrDT t).depth ≤ 3 * Nat.clog 2 (dtLeaves t) by
    have hcore := h (internalNodes t) t (le_refl _)
    have hL1 := dtLeaves_pos t
    have h2pow : 2 ^ (dtToAndOrDT t).depth ≤ (dtLeaves t) ^ 4 :=
      (Nat.pow_le_pow_right (by decide) hcore.2).trans (two_pow_three_clog_le_pow_four _ hL1)
    have hlog : ((dtToAndOrDT t).depth : ℝ) ≤ 4 * Real.logb 2 (dtLeaves t : ℝ) := by
      have hR : ((2 : ℝ) ^ (dtToAndOrDT t).depth) ≤ (dtLeaves t : ℝ) ^ 4 := by
        exact_mod_cast h2pow
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (dtToAndOrDT t).depth := by positivity
      have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hR
      rw [Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hl
      simpa using hl
    exact ⟨hcore.1, hcore.2, h2pow, hlog⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro t hm
      cases t with
      | leaf a =>
          simp only [dtToAndOrDT, AndOrDT.eval, PNP.QueryTFNP.QueryDT.eval, AndOrDT.depth,
            dtLeaves]
          exact ⟨fun _ => trivial, Nat.zero_le _⟩
      | branch v k =>
          have hhalves := splitHeavyNode_halves v k
          set u := PNP.QueryTFNP.QueryDT.branch v k
          set m0 := internalNodes u
          set sp := splitHeavyNode (m0 / 2) u v (dtDefaultLeaf u)
          have hm0_pos : 0 < m0 := by
            have := internalNodes_branch v k; dsimp only [m0, u]; omega
          have hsp := splitHeavyNode_spec (m0 / 2) u v (dtDefaultLeaf u)
            (Nat.div_lt_self hm0_pos (by decide))
          change _ ∧ _ ∧ _ ∧ _ ∧ ∀ x : Assignment n, _ = u.eval x at hsp
          have hltR : internalNodes sp.rest < m := by
            have := hhalves.1; dsimp only [sp, m0, u] at *; omega
          have hltL : internalNodes sp.left < m := by
            have := hhalves.2.1; dsimp only [sp, m0, u] at *; omega
          have hltRt : internalNodes sp.right < m := by
            have := hhalves.2.2.1; dsimp only [sp, m0, u] at *; omega
          have ihR := ih (internalNodes sp.rest) hltR sp.rest (le_refl _)
          have ihL := ih (internalNodes sp.left) hltL sp.left (le_refl _)
          have ihRt := ih (internalNodes sp.right) hltRt sp.right (le_refl _)
          refine ⟨fun x => ?_, ?_⟩
          · have hsp_eq : splitHeavyNode (internalNodes (PNP.QueryTFNP.QueryDT.branch v k) / 2)
                (PNP.QueryTFNP.QueryDT.branch v k) v
                (dtDefaultLeaf (PNP.QueryTFNP.QueryDT.branch v k)) = sp := rfl
            rw [dtToAndOrDT.eq_2, hsp_eq]
            dsimp only [AndOrDT.eval]
            have hor : (AndOrQuery.orQ sp.s0).eval x = false ↔ ∀ i ∈ sp.s0, x i = false := by
              dsimp only [AndOrQuery.eval]
              rw [decide_eq_false_iff_not]
              simp only [not_exists, not_and, Bool.not_eq_true]
            have hand : (AndOrQuery.andQ sp.s1).eval x = true ↔ ∀ i ∈ sp.s1, x i = true := by
              dsimp only [AndOrQuery.eval]
              rw [decide_eq_true_eq]
            have hvar : (AndOrQuery.andQ {sp.var}).eval x = x sp.var := by
              dsimp only [AndOrQuery.eval]
              cases hx : x sp.var <;> simp [hx]
            have hx := hsp.2.2.2.2 x
            cases h0 : (AndOrQuery.orQ sp.s0).eval x
            · simp only [Bool.false_eq_true, ↓reduceIte, AndOrDT.eval]
              have hs0 : ∀ i ∈ sp.s0, x i = false := hor.mp h0
              cases h1 : (AndOrQuery.andQ sp.s1).eval x
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hs1 : ¬ ∀ i ∈ sp.s1, x i = true := fun h => by
                  have := hand.mpr h; rw [h1] at this; cases this
                rw [ihR.1 x, ← hx, ite_eq_right]
                intro h
                exact False.elim (hs1 h.2)
              · simp only [↓reduceIte, AndOrDT.eval, hvar]
                have hs1 : ∀ i ∈ sp.s1, x i = true := hand.mp h1
                have hcond : (∀ i ∈ (splitHeavyNode (m0 / 2) u v (dtDefaultLeaf u)).s0, x i = false) ∧
                    ∀ i ∈ (splitHeavyNode (m0 / 2) u v (dtDefaultLeaf u)).s1, x i = true := ⟨hs0, hs1⟩
                have hvareq : x (splitHeavyNode (m0 / 2) u v (dtDefaultLeaf u)).var = x sp.var := rfl
                rw [← hx, ite_eq_left hcond, hvareq]
                cases hxv : x sp.var
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihL.1 x
                · simp only [↓reduceIte]; exact ihRt.1 x
            · simp only [↓reduceIte]
              have hs0 : ¬ ∀ i ∈ sp.s0, x i = false := fun h => by
                have := hor.mpr h; rw [h0] at this; cases this
              rw [ihR.1 x, ← hx, ite_eq_right]
              intro h
              exact False.elim (hs0 h.1)
          · rw [dtToAndOrDT.eq_2]
            dsimp only [AndOrDT.depth]
            have hdt : ∀ s : QueryDT n α, internalNodes s ≤ m0 / 2 →
                (dtToAndOrDT s).depth ≤ 3 * Nat.clog 2 (dtLeaves u) - 3 := by
              intro s hs
              have hleaf_eq : dtLeaves s = internalNodes s + 1 := by
                have := dtLeaves_pos s; dsimp only [internalNodes]; omega
              have hu_eq : dtLeaves u = m0 + 1 := by
                have := dtLeaves_pos u; dsimp only [m0, internalNodes]; omega
              have hs_clog : Nat.clog 2 (dtLeaves s) + 1 ≤ Nat.clog 2 (dtLeaves u) := by
                rw [hleaf_eq, hu_eq]
                exact (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1).trans
                  (clog_two_half_add_one_lt hm0_pos)
              have hs_depth : (dtToAndOrDT s).depth ≤ 3 * Nat.clog 2 (dtLeaves s) := by
                by_cases hsr : s = sp.rest
                · subst hsr; exact ihR.2
                · by_cases hsl : s = sp.left
                  · subst hsl; exact ihL.2
                  · exact (ih (internalNodes s) (by omega) s (le_refl _)).2
              omega
            have hrD : (dtToAndOrDT sp.rest).depth ≤ 3 * Nat.clog 2 (dtLeaves u) - 3 :=
              hdt sp.rest hhalves.2.2.2.1
            have hlD : (dtToAndOrDT sp.left).depth ≤ 3 * Nat.clog 2 (dtLeaves u) - 3 :=
              hdt sp.left hhalves.2.2.2.2.1
            have hrtD : (dtToAndOrDT sp.right).depth ≤ 3 * Nat.clog 2 (dtLeaves u) - 3 :=
              hdt sp.right hhalves.2.2.2.2.2
            have hcu : 1 ≤ Nat.clog 2 (dtLeaves u) := by
              have := dtLeaves_pos u
              have h2u : 1 < dtLeaves u := by
                dsimp only [m0, internalNodes] at hm0_pos; omega
              exact Nat.clog_pos (by decide) h2u
            change max ((if false then dtToAndOrDT sp.rest else
              AndOrDT.branch (.andQ sp.s1) fun b1 =>
                if b1 then AndOrDT.branch (.andQ {sp.var}) fun b2 =>
                  if b2 then dtToAndOrDT sp.right else dtToAndOrDT sp.left
                else dtToAndOrDT sp.rest).depth)
              (dtToAndOrDT sp.rest).depth + 1 ≤ 3 * Nat.clog 2 (dtLeaves u)
            simp only [AndOrDT.depth, Bool.false_eq_true, ↓reduceIte]
            omega

/-- **Repaired Lemma 4.3 (`[CDMRS22-E2]`):** For every `f : Assignment n → Bool`,
`D^{(∧,∨)-dt}(f) ≤ 3 · ⌈log₂ DSize^{dt}(f)⌉` (`2^{D^{(∧,∨)-dt}(f)} ≤ DSize^{dt}(f)^4`,
`≤ 4 log₂ DSize^{dt}(f)`), and likewise for randomized `(1 / 3)`-error complexity. -/
theorem lem_4_3_dt_to_andOrDT {n : ℕ} (f : Assignment n → Bool) {ε : ℚ} (hε : 0 ≤ ε) :
    dAndOrDT f ≤ 3 * Nat.clog 2 (dSizeDT f) ∧
    2 ^ dAndOrDT f ≤ (dSizeDT f) ^ 4 ∧
    (dAndOrDT f : ℝ) ≤ 4 * Real.logb 2 (dSizeDT f : ℝ) ∧
    rAndOrDT f ε hε ≤ 3 * Nat.clog 2 (rSizeDT f ε hε) ∧
    2 ^ rAndOrDT f ε hε ≤ (rSizeDT f ε hε) ^ 4 ∧
    (rAndOrDT f ε hε : ℝ) ≤ 4 * Real.logb 2 (rSizeDT f ε hε : ℝ) := by
  obtain ⟨t, htl, htf⟩ := dSizeDT_spec f
  have hts := dtToAndOrDT_spec t
  have hd_le : dAndOrDT f ≤ (dtToAndOrDT t).depth :=
    dAndOrDT_le_of_hasAndOrDTDepth ⟨dtToAndOrDT t, le_refl _, fun x => (hts.1 x).trans (htf x)⟩
  have hd1 : dAndOrDT f ≤ 3 * Nat.clog 2 (dSizeDT f) :=
    hd_le.trans (hts.2.1.trans (Nat.mul_le_mul_left 3 (Nat.clog_mono_right 2 htl.le)))
  have hd2 : 2 ^ dAndOrDT f ≤ (dSizeDT f) ^ 4 :=
    (Nat.pow_le_pow_right (by decide) hd_le).trans
      (hts.2.2.1.trans (Nat.pow_le_pow_left htl.le 4))
  have hd3 : (dAndOrDT f : ℝ) ≤ 4 * Real.logb 2 (dSizeDT f : ℝ) := by
    have hle1 : (dAndOrDT f : ℝ) ≤ ((dtToAndOrDT t).depth : ℝ) := by exact_mod_cast hd_le
    have hle2 : Real.logb 2 (dtLeaves t : ℝ) ≤ Real.logb 2 (dSizeDT f : ℝ) := by
      refine Real.logb_le_logb_of_le (by norm_num) ?_ (by exact_mod_cast htl.le)
      exact_mod_cast dtLeaves_pos t
    linarith [hts.2.2.2]
  obtain ⟨T, hTs, hTe⟩ := rSizeDT_spec f ε hε
  change T.size ≤ rSizeDT f ε hε at hTs
  let U : RandAndOrDT n Bool := T.map dtToAndOrDT
  have hUdepth : U.depth ≤ 3 * Nat.clog 2 (rSizeDT f ε hε) := by
    refine U.depth_le_of_all fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hl := (T.dtLeaves_le_size e₀ he₀).trans hTs
    exact (dtToAndOrDT_spec e₀.2).2.1.trans (Nat.mul_le_mul_left 3 (Nat.clog_mono_right 2 hl))
  have hUerr : ∀ x : Assignment n, U.errProb f x ≤ ε := fun x => by
    have heq : U.errProb f x = T.errProb f x := by
      dsimp only [RandAndOrDT.errProb, RandDT.errProb, RatFinDist.prob, RatFinDist.expect, U,
        RatFinDist.map]
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      dsimp only [Function.comp_def]
      simp only [(dtToAndOrDT_spec e.2).1 x]
    rw [heq]
    exact hTe x
  have hr1 : rAndOrDT f ε hε ≤ 3 * Nat.clog 2 (rSizeDT f ε hε) :=
    rAndOrDT_le_of_hasRandAndOrDTDepth hε ⟨U, hUdepth, hUerr⟩
  have hr2 : 2 ^ rAndOrDT f ε hε ≤ (rSizeDT f ε hε) ^ 4 :=
    (Nat.pow_le_pow_right (by decide) hr1).trans
      (two_pow_three_clog_le_pow_four _ (one_le_rSizeDT f ε hε))
  have hr3 : (rAndOrDT f ε hε : ℝ) ≤ 4 * Real.logb 2 (rSizeDT f ε hε : ℝ) := by
    have hR : ((2 : ℝ) ^ (rAndOrDT f ε hε)) ≤ (rSizeDT f ε hε : ℝ) ^ 4 := by
      exact_mod_cast hr2
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (rAndOrDT f ε hε) := by positivity
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hR
    rw [Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hl
    simpa using hl
  exact ⟨hd1, hd2, hd3, hr1, hr2, hr3⟩

/-- Variable support of an `AndOrQuery`. -/
def AndOrQuery.vars {n : ℕ} : AndOrQuery n → Finset (Fin n)
  | .andQ S => S
  | .orQ S => S

/-- Short-circuiting answer bit of an `AndOrQuery` (`false` for `∧`, `true` for `∨`). -/
def AndOrQuery.shortAns {n : ℕ} : AndOrQuery n → Bool
  | .andQ _ => false
  | .orQ _ => true

private theorem andOrQuery_eval_eq_shortAns_iff {n : ℕ} (q : AndOrQuery n) (x : Assignment n) :
    q.eval x = q.shortAns ↔ ∃ i ∈ q.vars, x i = q.shortAns := by
  cases q with
  | andQ S =>
      dsimp only [AndOrQuery.eval, AndOrQuery.shortAns, AndOrQuery.vars]
      rw [decide_eq_false_iff_not]
      simp only [not_forall, exists_prop, Bool.not_eq_true]
  | orQ S =>
      dsimp only [AndOrQuery.eval, AndOrQuery.shortAns, AndOrQuery.vars]
      rw [decide_eq_true_eq]

private theorem andOrQuery_eval_empty {n : ℕ} (q : AndOrQuery n) (hq : q.vars = ∅)
    (x : Assignment n) : q.eval x = !q.shortAns := by
  have hne : q.eval x ≠ q.shortAns := by
    intro h
    rw [andOrQuery_eval_eq_shortAns_iff, hq] at h
    rcases h with ⟨i, hi, _⟩
    exact Finset.notMem_empty i hi
  cases h : q.eval x <;> cases hs : q.shortAns <;> simp_all

private def AndOrQuery.withVars {n : ℕ} (S : Finset (Fin n)) : AndOrQuery n → AndOrQuery n
  | .andQ _ => .andQ S
  | .orQ _ => .orQ S

private theorem AndOrQuery.withVars_vars {n : ℕ} (S : Finset (Fin n)) (q : AndOrQuery n) :
    (q.withVars S).vars = S := by
  cases q <;> rfl

private theorem AndOrQuery.withVars_shortAns {n : ℕ} (S : Finset (Fin n)) (q : AndOrQuery n) :
    (q.withVars S).shortAns = q.shortAns := by
  cases q <;> rfl

private def AndOrQuery.restrict {n : ℕ} (i : Fin n) (b : Bool) (q : AndOrQuery n) :
    Option (AndOrQuery n) :=
  if i ∈ q.vars ∧ b = q.shortAns then none
  else some (q.withVars (q.vars.erase i))

private theorem andOrQuery_restrict_none {n : ℕ} {i : Fin n} {b : Bool} {q : AndOrQuery n}
    (h : q.restrict i b = none) {x : Assignment n} (hx : x i = b) :
    q.eval x = q.shortAns := by
  dsimp only [AndOrQuery.restrict] at h
  split_ifs at h with cond
  exact (andOrQuery_eval_eq_shortAns_iff q x).mpr ⟨i, cond.1, hx.trans cond.2⟩

private theorem andOrQuery_restrict_some {n : ℕ} {i : Fin n} {b : Bool} {q q' : AndOrQuery n}
    (h : q.restrict i b = some q') :
    q'.vars = q.vars.erase i ∧ ∀ x : Assignment n, x i = b → q'.eval x = q.eval x := by
  dsimp only [AndOrQuery.restrict] at h
  split_ifs at h with cond
  cases h
  have hvars : (q.withVars (q.vars.erase i)).vars = q.vars.erase i :=
    q.withVars_vars (q.vars.erase i)
  have hshort : (q.withVars (q.vars.erase i)).shortAns = q.shortAns :=
    q.withVars_shortAns (q.vars.erase i)
  refine ⟨hvars, fun x hx => ?_⟩
  by_cases hs : q.eval x = q.shortAns
  · rw [hs, ← hshort, andOrQuery_eval_eq_shortAns_iff, hvars]
    obtain ⟨j, hj, hjx⟩ := (andOrQuery_eval_eq_shortAns_iff q x).mp hs
    have hne : j ≠ i := fun hji => by subst hji; exact cond ⟨hj, hx.symm.trans hjx⟩
    exact ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, hjx.trans hshort.symm⟩
  · have hns : q.eval x = !q.shortAns := by
      cases hq1 : q.eval x <;> cases hq2 : q.shortAns <;> simp_all
    rw [hns]
    by_contra hbad
    have hbad' : (q.withVars (q.vars.erase i)).eval x = q.shortAns := by
      cases hw : (q.withVars (q.vars.erase i)).eval x <;> cases hq2 : q.shortAns <;> simp_all
    rw [← hshort, andOrQuery_eval_eq_shortAns_iff, hvars] at hbad'
    obtain ⟨j, hj, hjx⟩ := hbad'
    have hqeq : q.eval x = q.shortAns :=
      (andOrQuery_eval_eq_shortAns_iff q x).mpr ⟨j, (Finset.mem_erase.mp hj).2, hjx.trans hshort⟩
    exact hs hqeq

private def AndOrDT.restrict {n : ℕ} {α : Type} (i : Fin n) (b : Bool) :
    AndOrDT n α → AndOrDT n α
  | .leaf a => .leaf a
  | .branch q k =>
      match q.restrict i b with
      | none => (k q.shortAns).restrict i b
      | some q' => .branch q' fun ans => (k ans).restrict i b

private theorem andOrDT_restrict_eval {n : ℕ} {α : Type} (i : Fin n) (b : Bool) :
    ∀ (u : AndOrDT n α) {x : Assignment n}, x i = b → (u.restrict i b).eval x = u.eval x
  | .leaf _, _, _ => rfl
  | .branch q k, x, hx => by
      cases hq : q.restrict i b with
      | none =>
          have heq : (AndOrDT.branch q k).restrict i b = (k q.shortAns).restrict i b := by
            rw [AndOrDT.restrict.eq_2, hq]
          rw [heq]; dsimp only [AndOrDT.eval]
          rw [andOrQuery_restrict_none hq hx]
          exact andOrDT_restrict_eval i b (k q.shortAns) hx
      | some q' =>
          have heq : (AndOrDT.branch q k).restrict i b =
              .branch q' fun ans => (k ans).restrict i b := by
            rw [AndOrDT.restrict.eq_2, hq]
          rw [heq]; dsimp only [AndOrDT.eval]
          rw [(andOrQuery_restrict_some hq).2 x hx]
          exact andOrDT_restrict_eval i b (k (q.eval x)) hx

private theorem andOrDT_restrict_depth_le {n : ℕ} {α : Type} (i : Fin n) (b : Bool) :
    ∀ (u : AndOrDT n α), (u.restrict i b).depth ≤ u.depth
  | .leaf _ => le_refl 0
  | .branch q k => by
      cases hq : q.restrict i b with
      | none =>
          have heq : (AndOrDT.branch q k).restrict i b = (k q.shortAns).restrict i b := by
            rw [AndOrDT.restrict.eq_2, hq]
          rw [heq]
          have ih := andOrDT_restrict_depth_le i b (k q.shortAns)
          refine ih.trans (Nat.le_succ_of_le ?_)
          cases q.shortAns <;> simp [AndOrDT.depth]
      | some q' =>
          have heq : (AndOrDT.branch q k).restrict i b =
              .branch q' fun ans => (k ans).restrict i b := by
            rw [AndOrDT.restrict.eq_2, hq]
          rw [heq]; dsimp only [AndOrDT.depth]
          exact Nat.add_le_add_right
            (max_le_max (andOrDT_restrict_depth_le i b (k false))
              (andOrDT_restrict_depth_le i b (k true))) 1

private def AndOrDT.varsSubset {n : ℕ} {α : Type} (U : Finset (Fin n)) : AndOrDT n α → Prop
  | .leaf _ => True
  | .branch q k => q.vars ⊆ U ∧ ∀ b, (k b).varsSubset U

private theorem andOrDT_varsSubset_univ {n : ℕ} {α : Type} (u : AndOrDT n α) :
    u.varsSubset Finset.univ := by
  induction u with
  | leaf _ => trivial
  | branch q k ih => exact ⟨Finset.subset_univ _, ih⟩

private theorem andOrDT_restrict_varsSubset {n : ℕ} {α : Type} (i : Fin n) (b : Bool)
    {U : Finset (Fin n)} : ∀ {u : AndOrDT n α}, u.varsSubset U →
      (u.restrict i b).varsSubset (U.erase i)
  | .leaf _, _ => trivial
  | .branch q k, hu => by
      simp only [AndOrDT.restrict]
      cases hq : q.restrict i b with
      | none => simp only [hq]; exact andOrDT_restrict_varsSubset i b (hu.2 q.shortAns)
      | some q' =>
          simp only [hq]
          refine ⟨?_, fun ans => andOrDT_restrict_varsSubset i b (hu.2 ans)⟩
          rw [(andOrQuery_restrict_some hq).1]
          exact Finset.erase_subset_erase i hu.1

private theorem andOrDT_eval_empty {n : ℕ} {α : Type} {u : AndOrDT n α}
    (hu : u.varsSubset ∅) (x : Assignment n) : u.eval x = u.eval (assignZero n) := by
  induction u with
  | leaf _ => rfl
  | branch q k ih =>
      have hq : q.vars = ∅ := Finset.subset_empty.mp hu.1
      dsimp only [AndOrDT.eval]
      rw [andOrQuery_eval_empty q hq x, andOrQuery_eval_empty q hq (assignZero n)]
      exact ih (!q.shortAns) (hu.2 (!q.shortAns))

/-- Uniform compilation of an `(∧, ∨)`-DT `u` with queries supported in `U` into an
ordinary `QueryDT` (`[CDMRS22-E4]`). -/
noncomputable def andOrToDT {n : ℕ} {α : Type} (U : Finset (Fin n)) (u : AndOrDT n α) :
    u.varsSubset U → QueryDT n α :=
  match u with
  | .leaf a => fun _ => .leaf a
  | .branch q k => fun hU =>
      if _hUe : U = ∅ then .leaf ((AndOrDT.branch q k).eval (assignZero n))
      else if hq : q.vars.Nonempty then
        let v := hq.choose
        .branch v fun b =>
          if b = q.shortAns then
            andOrToDT (U.erase v) ((k q.shortAns).restrict v q.shortAns)
              (andOrDT_restrict_varsSubset v q.shortAns (hU.2 q.shortAns))
          else
            andOrToDT (U.erase v) ((AndOrDT.branch q k).restrict v (!q.shortAns))
              (andOrDT_restrict_varsSubset v (!q.shortAns) hU)
      else
        andOrToDT U (k (!q.shortAns)) (hU.2 (!q.shortAns))
termination_by (U.card, u.depth)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem (hU.1 hq.choose_spec))
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem (hU.1 hq.choose_spec))
  · refine Prod.Lex.right _ (Nat.lt_succ_of_le ?_)
    cases (!q.shortAns) <;> simp

private theorem binomSum_eq_min (n d : ℕ) : binomSum n d = binomSum n (min d n) := by
  dsimp only [binomSum]
  by_cases hdn : d ≤ n
  · rw [min_eq_left hdn]
  · rw [min_eq_right (by omega)]
    have hsplit : Finset.range (d + 1) =
        Finset.range (n + 1) ∪ (Finset.range (d + 1) \ Finset.range (n + 1)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]; omega
    have hdisj : Disjoint (Finset.range (n + 1)) (Finset.range (d + 1) \ Finset.range (n + 1)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    rw [hsplit, Finset.sum_union hdisj]
    have hz : ∑ k ∈ Finset.range (d + 1) \ Finset.range (n + 1), Nat.choose n k = 0 := by
      refine Finset.sum_eq_zero fun k hk => Nat.choose_eq_zero_of_lt ?_
      simp only [Finset.mem_sdiff, Finset.mem_range] at hk; omega
    rw [hz, add_zero]

private theorem binomSum_le_choose_add (n d : ℕ) : binomSum n d ≤ Nat.choose (n + d) d := by
  induction n generalizing d with
  | zero =>
      simp only [binomSum, Nat.zero_add, Nat.choose_self]
      have : ∑ i ∈ Finset.range (d + 1), Nat.choose 0 i =
          Nat.choose 0 0 + ∑ i ∈ (Finset.range (d + 1)).erase 0, Nat.choose 0 i := by
        symm
        exact Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ d))
      rw [this]
      have hz : ∑ i ∈ (Finset.range (d + 1)).erase 0, Nat.choose 0 i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        obtain ⟨hne, _⟩ := Finset.mem_erase.mp hi
        exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hne)
      simp [hz]
  | succ n ih =>
      induction d with
      | zero => simp [binomSum]
      | succ d _ =>
          rw [binomSum_succ_succ, Nat.succ_add, Nat.choose_succ_succ]
          refine Nat.add_le_add ?_ (ih (d + 1))
          have h1 : binomSum n d ≤ Nat.choose (n + d) d := ih d
          have h2 : Nat.choose (n + d) d ≤ Nat.choose (n + d + 1) d :=
            Nat.choose_le_succ (n + d) d
          rw [← Nat.add_assoc]
          exact h1.trans h2

private theorem andOrToDT_spec_aux {n : ℕ} {α : Type} :
    ∀ (c d : ℕ) (U : Finset (Fin n)) (u : AndOrDT n α) (hU : u.varsSubset U),
      U.card ≤ c → u.depth ≤ d →
      (∀ x : Assignment n, (andOrToDT U u hU).eval x = u.eval x) ∧
      dtLeaves (andOrToDT U u hU) ≤ binomSum U.card u.depth := by
  intro c
  induction c with
  | zero =>
      intro d U u hU hc _
      have hUe : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
      have hU0 : U.card = 0 := Finset.card_eq_zero.mpr hUe
      cases u with
      | leaf a =>
          rw [andOrToDT.eq_1]
          exact ⟨fun _ => rfl, by simp [dtLeaves, binomSum, AndOrDT.depth]⟩
      | branch q k =>
          rw [andOrToDT.eq_2]
          simp only [hUe, ↓reduceDIte, PNP.QueryTFNP.QueryDT.eval, dtLeaves]
          refine ⟨fun x => (andOrDT_eval_empty (hUe ▸ hU) x).symm, ?_⟩
          dsimp only [binomSum]
          rw [Finset.card_empty]
          have h0 : Nat.choose 0 0 = 1 := rfl
          exact h0 ▸ Finset.single_le_sum (f := fun j => Nat.choose 0 j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  | succ c ihc =>
      intro d
      induction d with
      | zero =>
          intro U u hU _ hd
          cases u with
          | leaf a =>
              rw [andOrToDT.eq_1]
              exact ⟨fun _ => rfl, by simp [dtLeaves, binomSum, AndOrDT.depth]⟩
          | branch q k => dsimp only [AndOrDT.depth] at hd; omega
      | succ d ihd =>
          intro U u hU hc hd
          cases u with
          | leaf a =>
              rw [andOrToDT.eq_1]
              exact ⟨fun _ => rfl, by simp [dtLeaves, binomSum, AndOrDT.depth]⟩
          | branch q k =>
              rw [andOrToDT.eq_2]
              by_cases hUe : U = ∅
              · simp only [hUe, ↓reduceDIte, PNP.QueryTFNP.QueryDT.eval, dtLeaves]
                refine ⟨fun x => (andOrDT_eval_empty (hUe ▸ hU) x).symm, ?_⟩
                dsimp only [binomSum]
                rw [Finset.card_empty]
                have h0 : Nat.choose 0 0 = 1 := rfl
                exact h0 ▸ Finset.single_le_sum (f := fun j => Nat.choose 0 j)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
              · simp only [hUe, ↓reduceDIte]
                by_cases hq : q.vars.Nonempty
                · simp only [hq, ↓reduceDIte]
                  set v := hq.choose
                  have hvU : v ∈ U := hU.1 hq.choose_spec
                  have hcard : (U.erase v).card = U.card - 1 := Finset.card_erase_of_mem hvU
                  have hlt : (U.erase v).card ≤ c := by
                    have := Finset.card_erase_lt_of_mem hvU; omega
                  set uS := (k q.shortAns).restrict v q.shortAns
                  set uL := (AndOrDT.branch q k).restrict v (!q.shortAns)
                  have ihS := ihc uS.depth (U.erase v) uS
                    (andOrDT_restrict_varsSubset v q.shortAns (hU.2 q.shortAns)) hlt (le_refl _)
                  have ihL := ihc uL.depth (U.erase v) uL
                    (andOrDT_restrict_varsSubset v (!q.shortAns) hU) hlt (le_refl _)
                  refine ⟨fun x => ?_, ?_⟩
                  · dsimp only [PNP.QueryTFNP.QueryDT.eval]
                    by_cases hxv : x v = q.shortAns
                    · rw [ite_eq_left hxv, ihS.1 x, andOrDT_restrict_eval v q.shortAns (k q.shortAns) hxv]
                      dsimp only [AndOrDT.eval]
                      have hqv : q.eval x = q.shortAns :=
                        (andOrQuery_eval_eq_shortAns_iff q x).mpr ⟨v, hq.choose_spec, hxv⟩
                      rw [hqv]
                    · have hxvn : x v = !q.shortAns := by
                        cases hx : x v <;> cases hs : q.shortAns <;> simp_all
                      rw [ite_eq_right hxv, ihL.1 x, andOrDT_restrict_eval v (!q.shortAns) (.branch q k) hxvn]
                  · have huS_sub := andOrDT_restrict_varsSubset v q.shortAns (hU.2 q.shortAns)
                    have huL_sub := andOrDT_restrict_varsSubset v (!q.shortAns) hU
                    have hdtL : dtLeaves (.branch v fun b => if b = q.shortAns then
                        andOrToDT (U.erase v) uS huS_sub else
                        andOrToDT (U.erase v) uL huL_sub) =
                        dtLeaves (andOrToDT (U.erase v) uS huS_sub) +
                          dtLeaves (andOrToDT (U.erase v) uL huL_sub) := by
                      dsimp only [dtLeaves]
                      cases q.shortAns <;> simp [add_comm]
                    rw [hdtL]
                    set dmax := max ((k false).depth) ((k true).depth)
                    have hSu : uS.depth ≤ dmax := (andOrDT_restrict_depth_le v q.shortAns _).trans
                      (by cases q.shortAns <;> simp [dmax])
                    have hLu : uL.depth ≤ dmax + 1 := andOrDT_restrict_depth_le v (!q.shortAns) _
                    have h1 : dtLeaves (andOrToDT (U.erase v) uS huS_sub) ≤
                        binomSum (U.card - 1) dmax :=
                      ihS.2.trans (hcard ▸ binomSum_mono_right (U.card - 1) hSu)
                    have h2 : dtLeaves (andOrToDT (U.erase v) uL huL_sub) ≤
                        binomSum (U.card - 1) (dmax + 1) :=
                      ihL.2.trans (hcard ▸ binomSum_mono_right (U.card - 1) hLu)
                    have hpos : 1 ≤ U.card :=
                      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hUe)
                    calc dtLeaves (andOrToDT (U.erase v) uS huS_sub) +
                          dtLeaves (andOrToDT (U.erase v) uL huL_sub)
                        ≤ binomSum (U.card - 1) dmax + binomSum (U.card - 1) (dmax + 1) :=
                          Nat.add_le_add h1 h2
                      _ = binomSum (U.card - 1 + 1) (dmax + 1) := (binomSum_succ_succ _ _).symm
                      _ = binomSum U.card (AndOrDT.branch q k).depth := by
                          rw [Nat.sub_add_cancel hpos]; rfl
                · simp only [hq, ↓reduceDIte]
                  have hkd : (k (!q.shortAns)).depth ≤ d := by
                    dsimp only [AndOrDT.depth] at hd
                    have hk1 : (k (!q.shortAns)).depth ≤ max (k false).depth (k true).depth := by
                      cases (!q.shortAns) <;> simp
                    omega
                  have ihK := ihd U (k (!q.shortAns)) (hU.2 (!q.shortAns)) hc hkd
                  refine ⟨fun x => ?_, ?_⟩
                  · have hqe : q.vars = ∅ := Finset.not_nonempty_iff_eq_empty.mp hq
                    dsimp only [AndOrDT.eval]
                    rw [andOrQuery_eval_empty q hqe x]
                    exact ihK.1 x
                  · refine ihK.2.trans (binomSum_mono_right U.card ?_)
                    dsimp only [AndOrDT.depth]
                    exact Nat.le_succ_of_le (by cases (!q.shortAns) <;> simp)

/-- **Repaired Lemma 4.4 (`[CDMRS22-E4]`):** Every `(∧, ∨)`-DT `u` of depth `d` on `n` bits
compiles into an ordinary `QueryDT` with `d_eff = min d n` and
`dtLeaves t ≤ binomSum n d_eff ≤ min (Nat.choose (n + d_eff) d_eff) ((n + 1) ^ d_eff)`. -/
theorem lem_4_4_andOrDT_to_dt {n : ℕ} {α : Type} (u : AndOrDT n α) :
    ∃ t : QueryDT n α, (∀ x : Assignment n, t.eval x = u.eval x) ∧
      dtLeaves t ≤ binomSum n (min u.depth n) ∧
      binomSum n (min u.depth n) ≤ Nat.choose (n + min u.depth n) (min u.depth n) ∧
      binomSum n (min u.depth n) ≤ (n + 1) ^ (min u.depth n) := by
  let t := andOrToDT Finset.univ u (andOrDT_varsSubset_univ u)
  have hs := andOrToDT_spec_aux Finset.univ.card u.depth Finset.univ u
    (andOrDT_varsSubset_univ u) (le_refl _) (le_refl _)
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hb0 : dtLeaves t ≤ binomSum n u.depth := by simpa [hcard] using hs.2
  have hb1 : dtLeaves t ≤ binomSum n (min u.depth n) := by
    rw [← binomSum_eq_min]
    exact hb0
  exact ⟨t, hs.1, hb1, binomSum_le_choose_add n _, binomSum_le_pow n _⟩

/-- **Lemma 4.2 (Relating `(∧, ∨)`-Depth to Ordinary DT Size):**
For every `f : Assignment n → Bool`, with `Ln = Nat.clog 2 (max 2 n)`:
1. `dSizeDT f ≤ (n + 1) ^ min (dAndOrDT f) n`, `dAndOrDT f ≤ 3 · ⌈log₂ DSize^{dt}(f)⌉`,
   and the exact `Real.logb 2` bilateral equivalence Eq. (2);
2. `rSizeDT f (1/3) ≤ (n + 1) ^ min (rAndOrDT f (1/3)) n`,
   `rAndOrDT f (1/3) ≤ 3 · ⌈log₂ RSize^{dt}_{1/3}(f)⌉`, and Eq. (3). -/
theorem lem_4_2_andOrDT_eq_bounds {n : ℕ} (f : Assignment n → Bool) :
    let Ln := Real.logb 2 ((max 2 n : ℕ) : ℝ)
    dSizeDT f ≤ (n + 1) ^ min (dAndOrDT f) n ∧
    dAndOrDT f ≤ 3 * Nat.clog 2 (dSizeDT f) ∧
    Real.logb 2 (dSizeDT f : ℝ) ≤ 2 * (dAndOrDT f : ℝ) * Ln ∧
    (dAndOrDT f : ℝ) ≤ 4 * Real.logb 2 (dSizeDT f : ℝ) ∧
    rSizeDT f (1 / 3) (by norm_num) ≤ (n + 1) ^ min (rAndOrDT f (1 / 3) (by norm_num)) n ∧
    rAndOrDT f (1 / 3) (by norm_num) ≤ 3 * Nat.clog 2 (rSizeDT f (1 / 3) (by norm_num)) ∧
    Real.logb 2 (rSizeDT f (1 / 3) (by norm_num) : ℝ) ≤
      2 * (rAndOrDT f (1 / 3) (by norm_num) : ℝ) * Ln ∧
    (rAndOrDT f (1 / 3) (by norm_num) : ℝ) ≤
      4 * Real.logb 2 (rSizeDT f (1 / 3) (by norm_num) : ℝ) := by
  intro Ln
  have h43 := lem_4_3_dt_to_andOrDT f (by norm_num : (0 : ℚ) ≤ 1 / 3)
  have hn_sq : n + 1 ≤ (max 2 n) ^ 2 := by
    by_cases hn : n ≤ 2
    · interval_cases n <;> decide
    · have hm : max 2 n = n := max_eq_right (by omega)
      rw [hm]; nlinarith
  have hd_size : dSizeDT f ≤ (n + 1) ^ min (dAndOrDT f) n := by
    obtain ⟨u, hud, huf⟩ := dAndOrDT_spec f
    obtain ⟨t, htu, htl, _, htp⟩ := lem_4_4_andOrDT_to_dt u
    have hdt : dSizeDT f ≤ dtLeaves t :=
      (dSizeDT_le_iff f (dtLeaves t)).mpr ⟨t, le_refl _, fun x => (htu x).trans (huf x)⟩
    have hmin : min u.depth n ≤ min (dAndOrDT f) n := min_le_min hud (le_refl n)
    exact hdt.trans ((htl.trans htp).trans (Nat.pow_le_pow_right (by omega) hmin))
  have hr_size : rSizeDT f (1 / 3) (by norm_num) ≤
      (n + 1) ^ min (rAndOrDT f (1 / 3) (by norm_num)) n := by
    obtain ⟨U, hUd, hUe⟩ := rAndOrDT_spec f (1 / 3) (by norm_num)
    let conv : AndOrDT n Bool → QueryDT n Bool := fun u => (lem_4_4_andOrDT_to_dt u).choose
    have hconv_eval : ∀ u x, (conv u).eval x = u.eval x := fun u x =>
      (lem_4_4_andOrDT_to_dt u).choose_spec.1 x
    have hconv_leaves : ∀ u, dtLeaves (conv u) ≤ (n + 1) ^ min u.depth n := fun u =>
      (lem_4_4_andOrDT_to_dt u).choose_spec.2.1.trans (lem_4_4_andOrDT_to_dt u).choose_spec.2.2.2
    let T : RandDT n Bool := U.map conv
    refine rSizeDT_le_of_hasRandDTSize (by norm_num) ⟨T, ?_, ?_⟩
    · refine T.size_le_of_all (Nat.one_le_pow _ _ (by omega)) fun e he => ?_
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      have hud : e₀.2.depth ≤ rAndOrDT f (1 / 3) (by norm_num) :=
        (U.depth_le e₀ he₀).trans hUd
      exact (hconv_leaves e₀.2).trans
        (Nat.pow_le_pow_right (by omega) (min_le_min hud (le_refl n)))
    · intro x
      have heq : T.errProb f x = U.errProb f x := by
        dsimp only [RandDT.errProb, RandAndOrDT.errProb, RatFinDist.prob, RatFinDist.expect, T,
          RatFinDist.map]
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun e _ => ?_
        dsimp only [Function.comp_def]
        simp only [hconv_eval e.2 x]
      rw [heq]; exact hUe x
  have hlog_step : ∀ (S D : ℕ), 1 ≤ S → S ≤ (n + 1) ^ min D n →
      Real.logb 2 (S : ℝ) ≤ 2 * (D : ℝ) * Ln := fun S D hS1 hSD => by
    have hS_max : (S : ℝ) ≤ ((max 2 n : ℕ) : ℝ) ^ (2 * D) := by
      have h1 : S ≤ ((max 2 n) ^ 2) ^ min D n :=
        hSD.trans (Nat.pow_le_pow_left hn_sq _)
      have h2 : ((max 2 n) ^ 2) ^ min D n ≤ (max 2 n) ^ (2 * D) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (min_le_left D n))
      exact_mod_cast h1.trans h2
    have hpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS1
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hS_max
    rw [Real.logb_pow] at hl
    simpa [Ln, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hl
  exact ⟨hd_size, h43.1, hlog_step _ _ (one_le_dSizeDT f) hd_size, h43.2.2.1,
    hr_size, h43.2.2.2.1, hlog_step _ _ (one_le_rSizeDT f _ _) hr_size, h43.2.2.2.2.2⟩

/-- **Theorem 4.1 (`(∧, ∨)`-Decision Tree Simulation):** For every `f : Assignment n → Bool`,
with `R = R^{(∧,∨)-dt}_{1/3}(f)` and `Ln = Nat.clog 2 (max 2 n)`:
`D^{(∧,∨)-dt}(f) ≤ 37632 · R^4 · Ln^7` and
`D^{(∧,∨)-dt}(f) ≤ 6422528 · R^4 · (log₂(max 2 n))^7`. -/
theorem thm_4_1_andOrDT_det_le_poly_rand {n : ℕ} (f : Assignment n → Bool) :
    let R := rAndOrDT f (1 / 3) (by norm_num)
    let Ln := Nat.clog 2 (max 2 n)
    dAndOrDT f ≤ 37632 * R ^ 4 * Ln ^ 7 ∧
    (dAndOrDT f : ℝ) ≤
      6422528 * (R : ℝ) ^ 4 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 7 := by
  intro R Ln
  have h42 := lem_4_2_andOrDT_eq_bounds f
  have h31 := thm_3_1_coverNum_and_dSizeDT f
  set S := rSizeDT f (1 / 3) (by norm_num)
  set Ls := Nat.clog 2 S
  have hn1_pow : n + 1 ≤ 2 ^ (2 * Ln) := by
    have h1 : n + 1 ≤ 2 * max 2 n := by omega
    have h2 : 2 * max 2 n ≤ 2 * 2 ^ Ln := Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)
    have h3 : 2 * 2 ^ Ln = 2 ^ (Ln + 1) := by rw [pow_succ']
    have h4 : 2 ^ (Ln + 1) ≤ 2 ^ (2 * Ln) := by
      refine Nat.pow_le_pow_right (by decide) ?_
      have : 1 ≤ Ln := Nat.clog_pos (by decide) (by omega : 1 < max 2 n)
      omega
    exact h1.trans (h2.trans (h3.trans_le h4))
  have hS_pow : S ≤ 2 ^ (2 * R * Ln) := by
    have h1 : S ≤ (n + 1) ^ min R n := h42.2.2.2.2.1
    have h2 : (n + 1) ^ min R n ≤ (2 ^ (2 * Ln)) ^ R :=
      (Nat.pow_le_pow_left hn1_pow _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) (min_le_left R n))
    rw [← pow_mul] at h2
    have h3 : 2 * Ln * R = 2 * R * Ln := by ring
    exact h1.trans (h2.trans_eq (by rw [h3]))
  have hLs_le : Ls ≤ 2 * R * Ln := (Nat.clog_le_iff_le_pow (by decide)).mpr hS_pow
  have hds_exp : dSizeDT f ≤ 2 ^ (12544 * R ^ 4 * Ln ^ 7) := by
    have h1 : 784 * Ls ^ 4 * Ln ^ 3 ≤ 784 * (2 * R * Ln) ^ 4 * Ln ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 784 (Nat.pow_le_pow_left hLs_le 4))
    have h2 : 784 * (2 * R * Ln) ^ 4 * Ln ^ 3 = 12544 * R ^ 4 * Ln ^ 7 := by ring
    exact h31.2.1.trans (Nat.pow_le_pow_right (by decide) (h1.trans_eq h2))
  have hd_nat : dAndOrDT f ≤ 37632 * R ^ 4 * Ln ^ 7 := by
    have hlog := (Nat.clog_le_iff_le_pow (by decide)).mpr hds_exp
    have h3 : 3 * Nat.clog 2 (dSizeDT f) ≤ 3 * (12544 * R ^ 4 * Ln ^ 7) :=
      Nat.mul_le_mul_left 3 hlog
    have hEq : 3 * (12544 * R ^ 4 * Ln ^ 7) = 37632 * R ^ 4 * Ln ^ 7 := by ring
    exact h42.2.1.trans (h3.trans_eq hEq)
  have hd_real : (dAndOrDT f : ℝ) ≤
      6422528 * (R : ℝ) ^ 4 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 7 := by
    have hLn_nn : 0 ≤ Real.logb 2 ((max 2 n : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ max 2 n))
    have hS1 := one_le_rSizeDT f (1 / 3) (by norm_num)
    have hS_nn : 0 ≤ Real.logb 2 (S : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hS1)
    have h1 : (dAndOrDT f : ℝ) ≤ 4 * Real.logb 2 (dSizeDT f : ℝ) := h42.2.2.2.1
    have h2 : 4 * Real.logb 2 (dSizeDT f : ℝ) ≤
        4 * (100352 * (Real.logb 2 (S : ℝ)) ^ 4 *
          (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3) :=
      mul_le_mul_of_nonneg_left h31.2.2.2 (by norm_num)
    have h3 : (Real.logb 2 (S : ℝ)) ^ 4 ≤
        (2 * (R : ℝ) * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hS_nn h42.2.2.2.2.2.2.1 4
    have h4 : 4 * (100352 * (Real.logb 2 (S : ℝ)) ^ 4 *
          (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3) ≤
        4 * (100352 * (2 * (R : ℝ) * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 4 *
          (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)) (by norm_num)
    have hEq : 4 * (100352 * (2 * (R : ℝ) * Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 4 *
          (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 3) =
        6422528 * (R : ℝ) ^ 4 * (Real.logb 2 ((max 2 n : ℕ) : ℝ)) ^ 7 := by ring
    exact h1.trans (h2.trans (h4.trans_eq hEq))
  exact ⟨hd_nat, hd_real⟩

/-! ## Section 4: Appendix A.3 Spreadness–Sensitivity Lower Bounds (`Thms A.7, A.9, Cor A.10, Thm A.11`) -/

/-- Monadic bind on finite rational distributions (`RatFinDist`). -/
def bindRatFinDist {α β : Type*} (D : RatFinDist α) (k : α → RatFinDist β) :
    RatFinDist β where
  entries := D.entries.flatMap fun e => (k e.2).entries.map fun e' => (e.1 * e'.1, e'.2)
  nonneg := fun e he => by
    obtain ⟨e₁, he₁, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he'
    exact mul_nonneg (D.nonneg e₁ he₁) ((k e₁.2).nonneg e₂ he₂)
  sum_one := by
    have haux : ∀ L : List (ℚ × α),
        ((L.flatMap fun e => (k e.2).entries.map fun e' => (e.1 * e'.1, e'.2)).map
          Prod.fst).sum = (L.map Prod.fst).sum := by
      intro L
      induction L with
      | nil => simp
      | cons e rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
            List.map_cons, List.sum_cons, Function.comp_def, ih]
          have hin : ((k e.2).entries.map fun e' => e.1 * e'.1).sum =
              e.1 * ((k e.2).entries.map Prod.fst).sum := by
            clear ih
            induction (k e.2).entries with
            | nil => simp
            | cons e' r' ih' => simp only [List.map_cons, List.sum_cons, ih']; ring
          rw [hin, (k e.2).sum_one, mul_one]
    exact (haux D.entries).trans D.sum_one

/-- Expectation law for `bindRatFinDist`. -/
theorem expect_bindRatFinDist {α β : Type*} (D : RatFinDist α) (k : α → RatFinDist β)
    (g : β → ℚ) : (bindRatFinDist D k).expect g = D.expect fun a => (k a).expect g := by
  dsimp only [RatFinDist.expect, bindRatFinDist]
  have haux : ∀ L : List (ℚ × α),
      ((L.flatMap fun e => (k e.2).entries.map fun e' => (e.1 * e'.1, e'.2)).map
        fun p => p.1 * g p.2).sum =
      (L.map fun e => e.1 * ((k e.2).entries.map fun e' => e'.1 * g e'.2).sum).sum := by
    intro L
    induction L with
    | nil => simp
    | cons e rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
          List.map_cons, List.sum_cons, Function.comp_def, ih]
        have hin : ((k e.2).entries.map fun e' => e.1 * e'.1 * g e'.2).sum =
            e.1 * ((k e.2).entries.map fun e' => e'.1 * g e'.2).sum := by
          clear ih
          induction (k e.2).entries with
          | nil => simp
          | cons e' r' ih' => simp only [List.map_cons, List.sum_cons, ih']; ring
        rw [hin]
  exact haux D.entries

/-- Uniform `RatFinDist` over a nonempty `List`. -/
def unifListRatFinDist {α : Type*} (xs : List α) (hne : xs ≠ []) : RatFinDist α where
  entries := xs.map fun a => ((1 : ℚ) / xs.length, a)
  nonneg := fun e he => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he; positivity
  sum_one := by
    rw [List.map_map]
    have hconst : ∀ (w : ℚ) (L : List α), (L.map (Prod.fst ∘ fun a => (w, a))).sum =
        (L.length : ℚ) * w := fun w L => by
      induction L with
      | nil => simp
      | cons a rest ih =>
          simp only [List.map_cons, Function.comp_def, List.sum_cons, List.length_cons,
            Nat.cast_add, Nat.cast_one] at ih ⊢
          rw [ih]; ring
    rw [hconst]
    have hlen : (xs.length : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (List.length_pos_of_ne_nil hne)
    field_simp [hlen]

/-- Convex mixture `p · D₁ + (1 - p) · D₂` of two `RatFinDist`s. -/
def mixRatFinDist {α : Type*} (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (D₁ D₂ : RatFinDist α) : RatFinDist α where
  entries := (D₁.entries.map fun e => (p * e.1, e.2)) ++
    (D₂.entries.map fun e => ((1 - p) * e.1, e.2))
  nonneg := fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp h1
      exact mul_nonneg hp0 (D₁.nonneg e₀ he₀)
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp h2
      exact mul_nonneg (sub_nonneg.mpr hp1) (D₂.nonneg e₀ he₀)
  sum_one := by
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have h1 : ∀ (c : ℚ) (L : List (ℚ × α)),
        (L.map (Prod.fst ∘ fun e => (c * e.1, e.2))).sum = c * (L.map Prod.fst).sum := by
      intro c L
      induction L with
      | nil => simp
      | cons a r ih =>
          simp only [List.map_cons, Function.comp_def, List.sum_cons] at ih ⊢
          rw [ih]; ring
    rw [h1 p D₁.entries, h1 (1 - p) D₂.entries, D₁.sum_one, D₂.sum_one]
    ring

/-- Expectation law for `mixRatFinDist`. -/
theorem expect_mixRatFinDist {α : Type*} (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (D₁ D₂ : RatFinDist α) (g : α → ℚ) :
    (mixRatFinDist p hp0 hp1 D₁ D₂).expect g = p * D₁.expect g + (1 - p) * D₂.expect g := by
  dsimp only [RatFinDist.expect, mixRatFinDist]
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 : ∀ (c : ℚ) (L : List (ℚ × α)),
      (L.map ((fun e : ℚ × α => e.1 * g e.2) ∘ fun e => (c * e.1, e.2))).sum =
        c * (L.map fun e => e.1 * g e.2).sum := by
    intro c L
    induction L with
    | nil => simp
    | cons a r ih =>
        simp only [List.map_cons, Function.comp_def, List.sum_cons] at ih ⊢
        rw [ih]; ring
  rw [h1 p D₁.entries, h1 (1 - p) D₂.entries]

/-- Probability law for `mixRatFinDist`. -/
theorem prob_mixRatFinDist {α : Type*} (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (D₁ D₂ : RatFinDist α) (ev : α → Bool) :
    (mixRatFinDist p hp0 hp1 D₁ D₂).prob ev = p * D₁.prob ev + (1 - p) * D₂.prob ev :=
  expect_mixRatFinDist p hp0 hp1 D₁ D₂ _

/-- Uniform distribution over a nonempty `Finset α`. -/
noncomputable def unifFinsetRatFinDist {α : Type*} (S : Finset α) (hne : S.Nonempty) :
    RatFinDist α :=
  unifListRatFinDist S.toList fun h => by
    obtain ⟨a, ha⟩ := hne
    have := Finset.mem_toList.mpr ha
    rw [h] at this; cases this

/-- Exact probability of a predicate `ev` under `unifFinsetRatFinDist S hne`:
`|(S.filter ev)| / |S|`. -/
theorem prob_unifFinsetRatFinDist {α : Type*} (S : Finset α) (hne : S.Nonempty)
    (ev : α → Bool) :
    (unifFinsetRatFinDist S hne).prob ev =
      ((S.filter fun a => ev a = true).card : ℚ) / S.card := by
  classical
  dsimp only [unifFinsetRatFinDist, unifListRatFinDist, RatFinDist.prob, RatFinDist.expect]
  rw [List.map_map]
  have hlen : S.toList.length = S.card := Finset.length_toList S
  have hsum : ∀ (w : ℚ) (L : List α),
      (L.map ((fun e : ℚ × α => e.1 * if ev e.2 then 1 else 0) ∘ fun a => (w, a))).sum =
      ((L.countP ev : ℕ) : ℚ) * w := fun w L => by
    induction L with
    | nil => simp
    | cons a r ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, Function.comp_def] at ih ⊢
        rw [ih]
        cases ha : ev a
        · simp [ha]
        · simp [ha, Nat.cast_add, Nat.cast_one]; ring
  have hcount : S.toList.countP ev = (S.filter fun a => ev a = true).card := by
    have hnd : (S.toList.filter ev).Nodup := S.nodup_toList.filter ev
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd]
    congr 1; ext a; simp
  rw [hsum, hcount, hlen]
  have hcard : (S.card : ℚ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  field_simp [hcard]

/-- Uniform `RatFinDist` over all assignments `Assignment n`. -/
noncomputable def unifAssignRatFinDist (n : ℕ) : RatFinDist (Assignment n) :=
  unifFinsetRatFinDist Finset.univ Finset.univ_nonempty

/-- Convert `NisanZuckermanExtractorCore.Dist α` into `RatFinDist α`. -/
noncomputable def distToRatFinDist {α : Type} [Fintype α]
    (D : PNP.NisanZuckermanExtractorCore.Dist α) : RatFinDist α where
  entries := (Finset.univ : Finset α).toList.map fun a => (D.p a, a)
  nonneg := fun e he => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact D.nonneg a
  sum_one := by
    rw [List.map_map]
    have hsum : ((Finset.univ : Finset α).toList.map (Prod.fst ∘ fun a => (D.p a, a))).sum =
        ∑ a : α, D.p a := by
      have h1 : ((Finset.univ : Finset α).toList.map (fun a => D.p a)).sum = ∑ a : α, D.p a := by
        rw [Finset.sum_eq_multiset_sum]
        rw [← Multiset.coe_toList (Finset.univ : Finset α).val, Multiset.map_coe, Multiset.sum_coe]
        rfl
      exact (congrArg List.sum (List.map_congr_left fun _ _ => rfl)).trans h1
    exact hsum.trans D.sum_one

/-- Distributional decision tree size predicate `HasDistDTSize f μ ε S`. -/
def HasDistDTSize {n : ℕ} (f : Assignment n → Bool) (μ : RatFinDist (Assignment n))
    (ε : ℚ) (S : ℕ) : Prop :=
  ∃ t : QueryDT n Bool, dtLeaves t ≤ S ∧ μ.prob (fun x => decide (t.eval x ≠ f x)) ≤ ε

/-- Distributional deterministic decision tree size complexity `DSize^{dt}_{μ, ε}(f)`. -/
noncomputable def dSizeDist {n : ℕ} (f : Assignment n → Bool) (μ : RatFinDist (Assignment n))
    (ε : ℚ) (hε : 0 ≤ ε) : ℕ :=
  @Nat.find (fun S => HasDistDTSize f μ ε S) (Classical.decPred _)
    (let t := PNP.DeterministicQueryLiftingCore.fullQueryDT f
     ⟨dtLeaves t, t, le_refl _, by
       have hc := (PNP.DeterministicQueryLiftingCore.fullQueryDT_spec f).2
       have hz : (fun x : Assignment n =>
           if decide (t.eval x ≠ f x) = true then (1 : ℚ) else 0) = fun _ => 0 :=
         funext fun x => by simp [t, hc x]
       dsimp only [RatFinDist.prob]
       rw [hz, μ.expect_const]
       exact hε⟩)

/-- Witness extraction for `dSizeDist f μ ε hε`. -/
theorem dSizeDist_spec {n : ℕ} (f : Assignment n → Bool) (μ : RatFinDist (Assignment n))
    (ε : ℚ) (hε : 0 ≤ ε) : HasDistDTSize f μ ε (dSizeDist f μ ε hε) :=
  @Nat.find_spec (fun S => HasDistDTSize f μ ε S) (Classical.decPred _) _

/-- Minimality criterion for `dSizeDist f μ ε hε`. -/
theorem dSizeDist_le_of_hasDistDTSize {n : ℕ} {f : Assignment n → Bool}
    {μ : RatFinDist (Assignment n)} {ε : ℚ} (hε : 0 ≤ ε) {S : ℕ}
    (h : HasDistDTSize f μ ε S) : dSizeDist f μ ε hε ≤ S :=
  @Nat.find_min' (fun k => HasDistDTSize f μ ε k) (Classical.decPred _) _ S h

private theorem randDT_expect_errProb_eq {n : ℕ} (T : RandDT n Bool)
    (μ : RatFinDist (Assignment n)) (f : Assignment n → Bool) :
    μ.expect (fun x => T.errProb f x) =
      T.expect (fun t => μ.prob fun x => decide (t.eval x ≠ f x)) := by
  dsimp only [RandDT.errProb, RatFinDist.prob, RatFinDist.expect]
  induction μ.entries with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hswap : ∀ L : List (ℚ × QueryDT n Bool),
          a.1 * (L.map fun e => e.1 * if decide (e.2.eval a.2 ≠ f a.2) then (1 : ℚ) else 0).sum +
            (L.map fun e => e.1 * (rest.map fun b =>
              b.1 * if decide (e.2.eval b.2 ≠ f b.2) then (1 : ℚ) else 0).sum).sum =
          (L.map fun e => e.1 * (a.1 * (if decide (e.2.eval a.2 ≠ f a.2) then (1 : ℚ) else 0) +
            (rest.map fun b =>
              b.1 * if decide (e.2.eval b.2 ≠ f b.2) then (1 : ℚ) else 0).sum)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons e es ihl => simp only [List.map_cons, List.sum_cons]; linarith
      exact hswap T.entries

/-- **Proposition C.1 (Easy Averaging Direction, `prop_c_1_dSize_mu_le_rSize`):**
For every distribution `μ` and error `ε ≥ 0`, `DSize^{dt}_{μ, ε}(f) ≤ RSize^{dt}_ε(f)`. -/
theorem prop_c_1_dSize_mu_le_rSize {n : ℕ} (f : Assignment n → Bool)
    (μ : RatFinDist (Assignment n)) (ε : ℚ) (hε : 0 ≤ ε) :
    (∀ S, HasRandDTSize f ε S → HasDistDTSize f μ ε S) ∧
    dSizeDist f μ ε hε ≤ rSizeDT f ε hε := by
  have hred : ∀ S, HasRandDTSize f ε S → HasDistDTSize f μ ε S := fun S ⟨T, hTs, hTe⟩ => by
    have hmu : μ.expect (fun x => T.errProb f x) ≤ ε :=
      (μ.expect_le_expect fun x => hTe x).trans (by rw [μ.expect_const])
    rw [randDT_expect_errProb_eq] at hmu
    have hexp_neg : T.expect (fun t => - μ.prob fun x => decide (t.eval x ≠ f x)) =
        - T.expect (fun t => μ.prob fun x => decide (t.eval x ≠ f x)) := by
      dsimp only [RatFinDist.expect]
      clear hmu
      induction T.entries with
      | nil => simp
      | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hneg_le : -ε ≤ T.expect (fun t => - μ.prob fun x => decide (t.eval x ≠ f x)) := by
      rw [hexp_neg]; linarith
    obtain ⟨e, he, hle⟩ := T.exists_mem_of_le_expect
      (fun t => - μ.prob fun x => decide (t.eval x ≠ f x)) (-ε) hneg_le
    exact ⟨e.2, (T.dtLeaves_le_size e he).trans hTs, by linarith⟩
  refine ⟨hred, ?_⟩
  exact dSizeDist_le_of_hasDistDTSize hε (hred _ (rSizeDT_spec f ε hε))

/-- Coordinates of a `BoolSubcube` fixed to `b`. -/
def subcubeDirFixed {n : ℕ} (c : BoolSubcube n) (b : Bool) : Finset (Fin n) :=
  c.fixed.filter fun i => c.assign i = b

/-- `b`-codimension of a `BoolSubcube`. -/
def subcubeDirCodim {n : ℕ} (c : BoolSubcube n) (b : Bool) : ℕ :=
  (subcubeDirFixed c b).card

/-- Distribution `μ` is `(k, κ)`-spread if every subcube of codimension `≥ k` has mass `≤ κ`. -/
def IsSpread {n : ℕ} (μ : RatFinDist (Assignment n)) (k : ℕ) (κ : ℚ) : Prop :=
  ∀ c : BoolSubcube n, k ≤ c.fixed.card → μ.prob (fun x => decide (c.mem x)) ≤ κ

/-- Distribution `μ` is `(k, κ, b)`-spread if every subcube of `b`-codimension `≥ k` has mass `≤ κ`. -/
def IsDirSpread {n : ℕ} (μ : RatFinDist (Assignment n)) (b : Bool) (k : ℕ) (κ : ℚ) : Prop :=
  ∀ c : BoolSubcube n, k ≤ subcubeDirCodim c b → μ.prob (fun x => decide (c.mem x)) ≤ κ

/-- List `BL` of pairwise disjoint sensitive blocks for `f` at `x` (optionally restricted to
`x i = c` when `dir = some c`). -/
def IsDisjointSensBlocks {n : ℕ} (f : Assignment n → Bool) (x : Assignment n)
    (dir : Option Bool) (BL : List (Finset (Fin n))) : Prop :=
  BL.Pairwise Disjoint ∧
    ∀ B ∈ BL, IsSensBlock f x B ∧ match dir with | none => True | some c => ∀ i ∈ B, x i = c

/-- Support membership helper (`0 < μ.prob (== x)`). -/
def inSupportRat {α : Type*} [DecidableEq α] (μ : RatFinDist α) (x : α) : Prop :=
  0 < μ.prob fun y => decide (y = x)

/-- Distribution `μ` is `(ℓ, b)`-sensitive w.r.t. `f`. -/
def IsSensitive {n : ℕ} (μ : RatFinDist (Assignment n)) (ℓ : ℕ) (b : Bool)
    (f : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, inSupportRat μ x →
    f x = b ∧ ∃ BL : List (Finset (Fin n)), ℓ ≤ BL.length ∧ IsDisjointSensBlocks f x none BL

/-- Distribution `μ` is `(ℓ, b, c)`-sensitive w.r.t. `f`. -/
def IsDirSensitive {n : ℕ} (μ : RatFinDist (Assignment n)) (c : Bool) (ℓ : ℕ) (b : Bool)
    (f : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, inSupportRat μ x →
    f x = b ∧ ∃ BL : List (Finset (Fin n)), ℓ ≤ BL.length ∧ IsDisjointSensBlocks f x (some c) BL

private theorem inSupport_of_entry_pos {α : Type*} [DecidableEq α] (μ : RatFinDist α)
    {e : ℚ × α} (he : e ∈ μ.entries) (hpos : 0 < e.1) : inSupportRat μ e.2 := by
  dsimp only [inSupportRat, RatFinDist.prob, RatFinDist.expect]
  have haux : ∀ L : List (ℚ × α), (∀ p ∈ L, 0 ≤ p.1) → e ∈ L →
      e.1 ≤ (L.map fun p => p.1 * if decide (p.2 = e.2) = true then (1 : ℚ) else 0).sum := by
    intro L hnn hel
    induction L with
    | nil => cases hel
    | cons a r ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hnn a List.mem_cons_self
        have htail : 0 ≤ (r.map fun p => p.1 * if decide (p.2 = e.2) = true then (1 : ℚ) else 0).sum :=
          List.sum_nonneg fun v hv => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
            exact mul_nonneg (hnn p (List.mem_cons_of_mem a hp)) (by split_ifs <;> norm_num)
        rcases List.mem_cons.mp hel with rfl | hr
        · simp only [decide_true, ↓reduceIte, mul_one]; linarith
        · have ih1 := ih (fun p hp => hnn p (List.mem_cons_of_mem a hp)) hr
          have ha1 : 0 ≤ a.1 * if decide (a.2 = e.2) = true then (1 : ℚ) else 0 :=
            mul_nonneg ha (by split_ifs <;> norm_num)
          linarith
  exact hpos.trans_le (haux μ.entries μ.nonneg he)

private def dtLeafSubcubes {n : ℕ} {α : Type} :
    BoolSubcube n → QueryDT n α → List (BoolSubcube n × α)
  | c, .leaf a => [(c, a)]
  | c, .branch v k =>
      dtLeafSubcubes ⟨insert v c.fixed, fun i => if i = v then false else c.assign i⟩ (k false) ++
      dtLeafSubcubes ⟨insert v c.fixed, fun i => if i = v then true else c.assign i⟩ (k true)

private theorem dtLeafSubcubes_length {n : ℕ} {α : Type} (c : BoolSubcube n) (t : QueryDT n α) :
    (dtLeafSubcubes c t).length = dtLeaves t := by
  induction t generalizing c with
  | leaf _ => rfl
  | branch v k ih =>
      simp only [dtLeafSubcubes, List.length_append, dtLeaves, ih false, ih true]

private theorem mem_step_subcube_iff {n : ℕ} {c : BoolSubcube n} {v : Fin n} (hv : v ∉ c.fixed)
    (b : Bool) (x : Assignment n) :
    (BoolSubcube.mk (insert v c.fixed) fun i => if i = v then b else c.assign i).mem x ↔
      c.mem x ∧ x v = b := by
  rw [BoolSubcube.mem_iff, BoolSubcube.mem_iff]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have hne : i ≠ v := fun heq => hv (heq ▸ hi)
      have := h i (Finset.mem_insert_of_mem hi)
      simpa [hne] using this
    · simpa using h v (Finset.mem_insert_self v c.fixed)
  · rintro ⟨hc, hxv⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hic
    · simpa using hxv
    · have hne : i ≠ v := fun heq => hv (heq ▸ hic)
      simpa [hne] using hc i hic

private theorem dtLeafSubcubes_countP {n : ℕ} {α : Type} [DecidableEq α]
    (active : Finset (Fin n)) (c : BoolSubcube n) (t : QueryDT n α)
    (hdisj : Disjoint active c.fixed) (hrep : NoRepeatOn active t)
    (b : α) (x : Assignment n) :
    ((dtLeafSubcubes c t).countP fun p => decide (p.1.mem x) && decide (p.2 = b)) =
      if decide (c.mem x) && decide (t.eval x = b) then 1 else 0 := by
  induction t generalizing active c with
  | leaf a =>
      by_cases hab : a = b <;> simp [dtLeafSubcubes, PNP.QueryTFNP.QueryDT.eval, hab]
  | branch v k ih =>
      obtain ⟨hv_act, hk_no⟩ := hrep
      have hv_fix : v ∉ c.fixed := fun h => Finset.disjoint_left.mp hdisj hv_act h
      have hdisj' : Disjoint (active.erase v) (insert v c.fixed) := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        rcases Finset.mem_erase.mp hi with ⟨hne, hi_act⟩
        rcases Finset.mem_insert.mp hi' with rfl | hi_fix
        · exact hne rfl
        · exact Finset.disjoint_left.mp hdisj hi_act hi_fix
      dsimp only [dtLeafSubcubes]
      rw [List.countP_append]
      have h1 := ih false (active.erase v)
        ⟨insert v c.fixed, fun i => if i = v then false else c.assign i⟩ hdisj' (hk_no false)
      have h2 := ih true (active.erase v)
        ⟨insert v c.fixed, fun i => if i = v then true else c.assign i⟩ hdisj' (hk_no true)
      rw [h1, h2]
      dsimp only [PNP.QueryTFNP.QueryDT.eval]
      by_cases hxv : x v = true
      · have hmF : (BoolSubcube.mk (insert v c.fixed)
            fun i => if i = v then false else c.assign i).mem x ↔ False := by
          rw [mem_step_subcube_iff hv_fix false x]; simp [hxv]
        have hmT : (BoolSubcube.mk (insert v c.fixed)
            fun i => if i = v then true else c.assign i).mem x ↔ c.mem x := by
          rw [mem_step_subcube_iff hv_fix true x]; simp [hxv]
        simp only [hxv, hmF, hmT, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          zero_add]
      · have hxvf : x v = false := Bool.eq_false_iff.mpr hxv
        have hmF : (BoolSubcube.mk (insert v c.fixed)
            fun i => if i = v then false else c.assign i).mem x ↔ c.mem x := by
          rw [mem_step_subcube_iff hv_fix false x]; simp [hxvf]
        have hmT : (BoolSubcube.mk (insert v c.fixed)
            fun i => if i = v then true else c.assign i).mem x ↔ False := by
          rw [mem_step_subcube_iff hv_fix true x]; simp [hxvf]
        simp only [hxvf, hmF, hmT, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          add_zero]

private theorem countP_non_disjoint_le {n : ℕ} (BL : List (Finset (Fin n)))
    (hpair : BL.Pairwise Disjoint) (F : Finset (Fin n)) :
    (BL.filter fun B => !decide (Disjoint B F)).length ≤ F.card := by
  induction BL generalizing F with
  | nil => simp
  | cons B rest ih =>
      obtain ⟨hBrest, hp⟩ := List.pairwise_cons.mp hpair
      simp only [List.filter_cons]
      by_cases hd : Disjoint B F
      · simp only [decide_eq_true hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih hp F
      · simp only [decide_eq_false hd, Bool.not_false, ↓reduceIte, List.length_cons]
        obtain ⟨i, hiB, hiF⟩ := Finset.not_disjoint_iff.mp hd
        have hperm : rest.filter (fun B' => !decide (Disjoint B' F)) =
            rest.filter (fun B' => !decide (Disjoint B' (F.erase i))) := by
          refine List.filter_congr fun B' hB' => ?_
          have hdisj : Disjoint B B' := hBrest B' hB'
          have hiB' : i ∉ B' := fun h => (Finset.disjoint_left.mp hdisj hiB) h
          have heq : Disjoint B' F ↔ Disjoint B' (F.erase i) := by
            simp only [Finset.disjoint_left, Finset.mem_erase]
            exact ⟨fun h j hj ⟨_, hjF⟩ => h hj hjF,
              fun h j hj hjF => by
                by_cases hji : j = i
                · exact hiB' (hji ▸ hj)
                · exact h hj ⟨hji, hjF⟩⟩
          by_cases h : Disjoint B' F
          · simp [h, heq.mp h]
          · have h2 : ¬ Disjoint B' (F.erase i) := fun hc => h (heq.mpr hc)
            simp [h, h2]
        rw [hperm]
        have hih := ih hp (F.erase i)
        have hcard := Finset.card_erase_lt_of_mem hiF
        omega

private theorem map_prob_sum_eq_expect_countP {α β : Type*} (μ : RatFinDist α)
    (L : List β) (pred : β → α → Bool) :
    (L.map fun p => μ.prob (pred p)).sum =
      μ.expect fun x => ((L.countP fun p => pred p x : ℕ) : ℚ) := by
  induction L with
  | nil => simp [RatFinDist.expect_const]
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
      dsimp only [RatFinDist.prob, RatFinDist.expect]
      clear ih
      have hsum : ∀ L : List (ℚ × α),
          (L.map fun e => e.1 * if pred p e.2 = true then (1 : ℚ) else 0).sum +
            (L.map fun e => e.1 * ((rest.countP (fun q => pred q e.2) : ℕ) : ℚ)).sum =
          (L.map fun e => e.1 * (((rest.countP (fun q => pred q e.2) +
            if pred p e.2 = true then 1 else 0 : ℕ) : ℚ))).sum := by
        intro L
        induction L with
        | nil => simp
        | cons u us ihu =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              List.map_cons, List.sum_cons, ← ihu]
            cases hpred : pred p u.2
            · simp only [hpred, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; ring
            · simp only [hpred, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
      exact hsum μ.entries

private theorem countP_filter_eq_countP_and {α : Type*} (p q : α → Bool) :
    ∀ L : List α, (L.filter q).countP p = L.countP fun a => p a && q a
  | [] => by simp
  | a :: as => by
      simp only [List.filter_cons, List.countP_cons]
      have ih := countP_filter_eq_countP_and p q as
      cases hpa : p a <;> cases hqa : q a <;> simp [hpa, hqa, ih]

private theorem countP_filter_le {α : Type*} (p q : α → Bool) :
    ∀ L : List α, (L.filter q).countP p ≤ L.countP p
  | [] => by simp
  | a :: as => by
      simp only [List.filter_cons, List.countP_cons]
      have ih := countP_filter_le p q as
      cases hqa : q a
      · simp [hqa]; omega
      · simp [hqa, List.countP_cons]; omega

private theorem length_filter_add_not {α : Type*} (q : α → Bool) :
    ∀ L : List α, (L.filter q).length + (L.filter fun a => !q a).length = L.length
  | [] => by simp
  | a :: as => by
      simp only [List.filter_cons, List.length_cons]
      have ih := length_filter_add_not q as
      cases hqa : q a <;> simp [hqa] <;> omega

private theorem countP_filter_split {α : Type*} (p q : α → Bool) :
    ∀ L : List α, L.countP p = (L.filter q).countP p + (L.filter fun a => !q a).countP p
  | [] => by simp
  | a :: as => by
      simp only [List.filter_cons, List.countP_cons]
      have ih := countP_filter_split p q as
      cases hqa : q a <;> simp [hqa, List.countP_cons] <;> omega

private theorem expect_le_expect_supp {α : Type*} (D : RatFinDist α) (g₁ g₂ : α → ℚ)
    (h : ∀ e ∈ D.entries, 0 < e.1 → g₁ e.2 ≤ g₂ e.2) : D.expect g₁ ≤ D.expect g₂ := by
  dsimp only [RatFinDist.expect]
  have haux : ∀ L : List (ℚ × α), (∀ e ∈ L, 0 ≤ e.1) →
      (∀ e ∈ L, 0 < e.1 → g₁ e.2 ≤ g₂ e.2) →
      (L.map fun e => e.1 * g₁ e.2).sum ≤ (L.map fun e => e.1 * g₂ e.2).sum := by
    intro L hnn hle
    induction L with
    | nil => simp
    | cons e es ih =>
        simp only [List.map_cons, List.sum_cons]
        have he1 : e.1 * g₁ e.2 ≤ e.1 * g₂ e.2 := by
          by_cases hep : e.1 = 0
          · simp [hep]
          · have hpos : 0 < e.1 := lt_of_le_of_ne (hnn e List.mem_cons_self) (Ne.symm hep)
            exact mul_le_mul_of_nonneg_left (hle e List.mem_cons_self hpos) hpos.le
        have htail := ih (fun u hu => hnn u (List.mem_cons_of_mem e hu))
          (fun u hu => hle u (List.mem_cons_of_mem e hu))
        linarith
  exact haux D.entries D.nonneg h

private theorem list_filter_map_prob_ge {α β : Type*} (p : β → Bool) (f : β → α) (q : α → Bool)
    (c : ℚ) (hc : 0 ≤ c) (hgood : ∀ b, p b = true → q (f b) = true) :
    ∀ L : List β, ((L.filter p).length : ℚ) * c ≤
      ((L.map f).map fun y => c * if q y = true then (1 : ℚ) else 0).sum
  | [] => by simp
  | b :: bs => by
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      have ih := list_filter_map_prob_ge p f q c hc hgood bs
      by_cases hb : p b = true
      · have hqb := hgood b hb
        simp only [hb, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          hqb, mul_one]
        linarith
      · have hbf : p b = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ c * if q (f b) = true then (1 : ℚ) else 0 := by
          split_ifs <;> linarith
        linarith

private def relevantFixed {n : ℕ} (dir : Option Bool) (c : BoolSubcube n) : Finset (Fin n) :=
  match dir with
  | none => c.fixed
  | some d => subcubeDirFixed c d

/-- Core unified **Theorem A.7** lower bound covering both unpolarized (`dir = none`) and
directional (`dir = some c`) spreadness–sensitivity pairs. -/
theorem thm_a_7_core {n : ℕ} (f : Assignment n → Bool) (μ₀ : RatFinDist (Assignment n))
    (dir : Option Bool) (ℓ : ℕ) (b : Bool) (κ : ℚ)
    (hsens : ∀ x : Assignment n, inSupportRat μ₀ x →
      f x = b ∧ ∃ BL : List (Finset (Fin n)), ℓ ≤ BL.length ∧ IsDisjointSensBlocks f x dir BL)
    (hspr : ∀ c : BoolSubcube n, (ℓ + 1) / 2 ≤ (relevantFixed dir c).card →
      μ₀.prob (fun x => decide (c.mem x)) ≤ κ) :
    (2 / 5 : ℚ) ≤ (rSizeDT f (1 / 10) (by norm_num) : ℚ) * κ := by
  classical
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have h1 : (1 : ℚ) ≤ κ := by
      have h0 : μ₀.prob (fun x => decide ((BoolSubcube.mk ∅ fun _ => false).mem x)) ≤ κ :=
        hspr ⟨∅, fun _ => false⟩ (by simp [relevantFixed, subcubeDirFixed])
      have hid : μ₀.prob (fun x => decide ((BoolSubcube.mk ∅ fun _ => false).mem x)) = 1 := by
        have htr : (fun x : Assignment n =>
            if decide ((BoolSubcube.mk ∅ fun _ => false).mem x) = true then (1 : ℚ) else 0) =
            fun _ => 1 := funext fun x => by simp [BoolSubcube.mem_iff]
        dsimp only [RatFinDist.prob]
        rw [htr, μ₀.expect_const]
      linarith
    have hS : (1 : ℚ) ≤ (rSizeDT f (1 / 10) (by norm_num) : ℚ) := by
      exact_mod_cast one_le_rSizeDT f (1 / 10) (by norm_num)
    nlinarith
  · have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
    let m := (ℓ + 1) / 2
    let pickStep : Assignment n → RatFinDist (Assignment n) := fun x =>
      if hx : inSupportRat μ₀ x then
        let BL := (hsens x hx).2.choose
        unifListRatFinDist (BL.map (flipBlock x)) (by
          have hBL := (hsens x hx).2.choose_spec
          intro hemp
          have hBL_len := (hsens x hx).2.choose_spec.1
          have hl : (BL.map (flipBlock x)).length = 0 := congrArg List.length hemp
          rw [List.length_map] at hl
          dsimp only [BL] at hl
          omega)
      else RatFinDist.pure x
    let μ₁ : RatFinDist (Assignment n) := bindRatFinDist μ₀ pickStep
    let μ : RatFinDist (Assignment n) := mixRatFinDist (1 / 2) (by norm_num) (by norm_num) μ₀ μ₁
    have hS_dist := (prop_c_1_dSize_mu_le_rSize f μ (1 / 10) (by norm_num)).1
      _ (rSizeDT_spec f (1 / 10) (by norm_num))
    obtain ⟨t₀, htle, hterr⟩ := hS_dist
    let t := pruneDT (fun _ => none) t₀
    have htle' : dtLeaves t ≤ rSizeDT f (1 / 10) (by norm_num) :=
      (dtLeaves_pruneDT_le t₀ (fun _ => none)).trans htle
    have hterr' : μ.prob (fun x => decide (t.eval x ≠ f x)) ≤ 1 / 10 := by
      have hid : (fun x : Assignment n => decide (t.eval x ≠ f x)) =
          fun x => decide (t₀.eval x ≠ f x) := funext fun x => by
        simp [t, pruneDT_eval t₀ (fun _ => none) x fun _ _ h => by cases h]
      rw [hid]; exact hterr
    have hμ0_err : μ₀.prob (fun x => decide (t.eval x ≠ b)) ≤ 1 / 5 := by
      have h0eq : μ₀.prob (fun x => decide (t.eval x ≠ b)) =
          μ₀.prob (fun x => decide (t.eval x ≠ f x)) := by
        dsimp only [RatFinDist.prob, RatFinDist.expect]
        congr 1
        refine List.map_congr_left fun e he => ?_
        by_cases hep : e.1 = 0
        · simp [hep]
        · have hpos : 0 < e.1 := lt_of_le_of_ne (μ₀.nonneg e he) (Ne.symm hep)
          have hfx := (hsens e.2 (inSupport_of_entry_pos μ₀ he hpos)).1
          simp [hfx]
      rw [prob_mixRatFinDist] at hterr'
      have h1nn := (μ₁.prob_bounds (fun x => decide (t.eval x ≠ f x))).1
      rw [h0eq]
      linarith
    have hμ1_err : μ₁.prob (fun x => decide (t.eval x = b)) ≤ 1 / 5 := by
      have h1eq : μ₁.prob (fun x => decide (t.eval x = b)) =
          μ₁.prob (fun x => decide (t.eval x ≠ f x)) := by
        have hstep : ∀ x : Assignment n, inSupportRat μ₀ x →
            (pickStep x).prob (fun y => decide (t.eval y = b)) =
              (pickStep x).prob (fun y => decide (t.eval y ≠ f y)) := fun x hx => by
          dsimp only [pickStep]
          rw [dite_eq_left hx]
          set BL := (hsens x hx).2.choose
          have hBL := (hsens x hx).2.choose_spec
          have hfx := (hsens x hx).1
          dsimp only [unifListRatFinDist, RatFinDist.prob, RatFinDist.expect]
          congr 1
          refine List.map_congr_left fun e he => ?_
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hy
          have hsensB := (hBL.2.2 B hB).1
          have hfy : f (flipBlock x B) = !b := by
            have := hsensB
            dsimp only [IsSensBlock] at this
            rw [hfx] at this
            cases hfb : f (flipBlock x B) <;> cases b <;> simp_all
          simp [hfy]
        have hfull : ∀ (ev₁ ev₂ : Assignment n → Bool),
            (∀ x, inSupportRat μ₀ x → (pickStep x).prob ev₁ = (pickStep x).prob ev₂) →
            μ₁.prob ev₁ = μ₁.prob ev₂ := fun ev₁ ev₂ hev => by
          dsimp only [μ₁, RatFinDist.prob]
          rw [expect_bindRatFinDist, expect_bindRatFinDist]
          dsimp only [RatFinDist.expect]
          congr 1
          refine List.map_congr_left fun e he => ?_
          by_cases hep : e.1 = 0
          · simp [hep]
          · have hpos : 0 < e.1 := lt_of_le_of_ne (μ₀.nonneg e he) (Ne.symm hep)
            have h1 := hev e.2 (inSupport_of_entry_pos μ₀ he hpos)
            dsimp only [RatFinDist.prob, RatFinDist.expect] at h1
            rw [h1]
        exact hfull _ _ hstep
      rw [prob_mixRatFinDist] at hterr'
      have h0nn := (μ₀.prob_bounds (fun x => decide (t.eval x ≠ f x))).1
      rw [h1eq]
      linarith
    let c0 : BoolSubcube n := ⟨∅, fun _ => false⟩
    let L := dtLeafSubcubes c0 t
    let Lb := L.filter fun p => decide (p.2 = b)
    let Lshort := Lb.filter fun p => decide ((relevantFixed dir p.1).card < m)
    let Llong := Lb.filter fun p => !decide ((relevantFixed dir p.1).card < m)
    have hsum_Lb : ∀ (ν : RatFinDist (Assignment n)),
        (Lb.map fun p => ν.prob fun x => decide (p.1.mem x)).sum =
          ν.prob fun x => decide (t.eval x = b) := fun ν => by
      rw [map_prob_sum_eq_expect_countP]
      dsimp only [RatFinDist.prob]
      congr 1; funext x
      have hcnt : Lb.countP (fun p => decide (p.1.mem x)) =
          L.countP (fun p => decide (p.1.mem x) && decide (p.2 = b)) :=
        countP_filter_eq_countP_and _ _ L
      have hc0 : c0.mem x = true := by simp [c0, BoolSubcube.mem_iff]
      rw [hcnt, dtLeafSubcubes_countP Finset.univ c0 t (Finset.disjoint_empty_right _)
        (pruneDT_noRepeatOn t₀ (fun _ => none) Finset.univ fun _ _ => Finset.mem_univ _) b x, hc0]
      simp
    have hshort_le_mu1 :
        (Lshort.map fun p => μ₁.prob fun x => decide (p.1.mem x)).sum ≤ 1 / 5 := by
      have h1 : (Lshort.map fun p => μ₁.prob fun x => decide (p.1.mem x)).sum ≤
          (Lb.map fun p => μ₁.prob fun x => decide (p.1.mem x)).sum := by
        rw [map_prob_sum_eq_expect_countP, map_prob_sum_eq_expect_countP]
        refine μ₁.expect_le_expect fun x => ?_
        exact_mod_cast countP_filter_le (fun p => decide (p.1.mem x))
          (fun p => decide ((relevantFixed dir p.1).card < m)) Lb
      exact h1.trans ((hsum_Lb μ₁).symm ▸ hμ1_err)
    have hshort_half : ∀ p ∈ Lshort,
        μ₀.prob (fun x => decide (p.1.mem x)) ≤
          2 * μ₁.prob (fun x => decide (p.1.mem x)) := fun p hp => by
      have hcard_lt : (relevantFixed dir p.1).card < m := by
        have := (List.mem_filter.mp hp).2
        simpa using this
      have hstep : ∀ x : Assignment n, inSupportRat μ₀ x →
          (if decide (p.1.mem x) then (1 : ℚ) else 0) ≤
            2 * (pickStep x).prob (fun y => decide (p.1.mem y)) := fun x hx => by
        by_cases hxp : p.1.mem x
        · simp only [hxp, ↓reduceIte]
          dsimp only [pickStep]
          rw [dite_eq_left hx]
          set BL := (hsens x hx).2.choose
          have hBL := (hsens x hx).2.choose_spec
          have hlen_ge : ℓ ≤ BL.length := hBL.1
          have hdisj : (BL.filter fun B => decide (Disjoint B (relevantFixed dir p.1))).length * 2 ≥
              BL.length := by
            have hbad := countP_non_disjoint_le BL hBL.2.1 (relevantFixed dir p.1)
            have hsum_len := length_filter_add_not (fun B => decide (Disjoint B (relevantFixed dir p.1))) BL
            omega
          have hgood : ∀ B ∈ BL, Disjoint B (relevantFixed dir p.1) →
              p.1.mem (flipBlock x B) := fun B hB hBd => by
            rw [BoolSubcube.mem_iff]
            intro i hi
            have hi_not_B : i ∉ B := by
              intro hiB
              cases hdir : dir with
              | none =>
                  have hi_rel : i ∈ relevantFixed dir p.1 := by simp [relevantFixed, hdir, hi]
                  exact (Finset.disjoint_left.mp hBd hiB) hi_rel
              | some d =>
                  have hdir' : dir = some d := hdir
                  have hxd := (hBL.2.2 B hB).2
                  rw [hdir'] at hxd
                  have hxi : x i = d := hxd i hiB
                  have hpi : p.1.assign i = x i := ((BoolSubcube.mem_iff p.1 x).mp hxp i hi).symm
                  have hi_rel : i ∈ relevantFixed dir p.1 := by
                    simp [relevantFixed, hdir, subcubeDirFixed, hi, hpi, hxi]
                  exact (Finset.disjoint_left.mp hBd hiB) hi_rel
            have := ((BoolSubcube.mem_iff p.1 x).mp hxp i hi)
            dsimp only [flipBlock]
            simp [hi_not_B, this]
          dsimp only [RatFinDist.prob, RatFinDist.expect, unifListRatFinDist]
          have hlen_pos : (0 : ℚ) < BL.length := by
            exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 1) (hℓ1.trans hlen_ge))
          have hlen_eq : (BL.map (flipBlock x)).length = BL.length := List.length_map _
          have hsum_ge :
              (BL.filter fun B => decide (Disjoint B (relevantFixed dir p.1))).length *
                ((1 : ℚ) / (BL.map (flipBlock x)).length) ≤
              ((BL.map (flipBlock x)).map fun y => ((1 : ℚ) / (BL.map (flipBlock x)).length) *
                if decide (p.1.mem y) = true then (1 : ℚ) else 0).sum := by
            have hgood' : ∀ B ∈ BL, decide (Disjoint B (relevantFixed dir p.1)) = true →
                decide (p.1.mem (flipBlock x B)) = true := fun B hB hBd =>
              decide_eq_true (hgood B hB (of_decide_eq_true hBd))
            have hle := list_filter_map_prob_ge
              (fun B => decide (B ∈ BL) && decide (Disjoint B (relevantFixed dir p.1)))
              (flipBlock x) (fun y => decide (p.1.mem y)) ((1 : ℚ) / (BL.map (flipBlock x)).length)
              (by positivity)
              (fun B h => by
                obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
                exact hgood' B (of_decide_eq_true h1) h2) BL
            have hf_eq : BL.filter (fun B => decide (B ∈ BL) && decide (Disjoint B (relevantFixed dir p.1))) =
                BL.filter (fun B => decide (Disjoint B (relevantFixed dir p.1))) :=
              List.filter_congr fun B hB => by simp [hB]
            rw [hf_eq] at hle
            exact hle
          have hhalf : (1 : ℚ) ≤ 2 *
              ((BL.filter fun B => decide (Disjoint B (relevantFixed dir p.1))).length *
                ((1 : ℚ) / BL.length)) := by
            have hcast : (BL.length : ℚ) ≤ 2 *
                ((BL.filter fun B => decide (Disjoint B (relevantFixed dir p.1))).length : ℚ) := by
              exact_mod_cast (by omega :
                BL.length ≤ 2 * (BL.filter fun B => decide (Disjoint B (relevantFixed dir p.1))).length)
            field_simp [hlen_pos.ne']
            linarith
          have hmap_simp :
              ((BL.map (flipBlock x)).map (fun y => ((1 : ℚ) / (BL.map (flipBlock x)).length, y))).map
                (fun e => e.1 * if decide (p.1.mem e.2) = true then (1 : ℚ) else 0) =
              (BL.map (flipBlock x)).map fun y => ((1 : ℚ) / (BL.map (flipBlock x)).length) *
                if decide (p.1.mem y) = true then (1 : ℚ) else 0 := by
            rw [List.map_map]; rfl
          rw [hmap_simp]
          have hsum_ge' : (BL.filter fun B => decide (Disjoint B (relevantFixed dir p.1))).length *
              ((1 : ℚ) / BL.length) ≤
              ((BL.map (flipBlock x)).map fun y => ((1 : ℚ) / (BL.map (flipBlock x)).length) *
                if decide (p.1.mem y) = true then (1 : ℚ) else 0).sum := by
            simpa [hlen_eq] using hsum_ge
          simp only [decide_true, ↓reduceIte]
          linarith
        · simp only [hxp, decide_false, Bool.false_eq_true, ↓reduceIte]
          have := ((pickStep x).prob_bounds (fun y => decide (p.1.mem y))).1
          linarith
      have hbound : μ₀.prob (fun x => decide (p.1.mem x)) ≤
          μ₀.expect fun x => 2 * (pickStep x).prob (fun y => decide (p.1.mem y)) := by
        dsimp only [RatFinDist.prob]
        exact expect_le_expect_supp μ₀ _ _ fun e he hpos =>
          hstep e.2 (inSupport_of_entry_pos μ₀ he hpos)
      have hexp2 : μ₀.expect (fun x => 2 * (pickStep x).prob (fun y => decide (p.1.mem y))) =
          2 * μ₁.prob (fun y => decide (p.1.mem y)) := by
        dsimp only [μ₁, RatFinDist.prob]
        rw [expect_bindRatFinDist]
        dsimp only [RatFinDist.expect, RatFinDist.prob]
        clear hbound hstep
        induction μ₀.entries with
        | nil => simp
        | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      exact hbound.trans_eq hexp2
    have hshort_mu0 : (Lshort.map fun p => μ₀.prob fun x => decide (p.1.mem x)).sum ≤ 2 / 5 := by
      have h1 : (Lshort.map fun p => μ₀.prob fun x => decide (p.1.mem x)).sum ≤
          2 * (Lshort.map fun p => μ₁.prob fun x => decide (p.1.mem x)).sum := by
        have haux : ∀ ps : List (BoolSubcube n × Bool),
            (∀ p ∈ ps, μ₀.prob (fun x => decide (p.1.mem x)) ≤
              2 * μ₁.prob (fun x => decide (p.1.mem x))) →
            (ps.map fun p => μ₀.prob fun x => decide (p.1.mem x)).sum ≤
              2 * (ps.map fun p => μ₁.prob fun x => decide (p.1.mem x)).sum := by
          intro ps hps
          induction ps with
          | nil => simp
          | cons q qs ih =>
              simp only [List.map_cons, List.sum_cons]
              have hq := hps q List.mem_cons_self
              have hqs := ih fun u hu => hps u (List.mem_cons_of_mem q hu)
              linarith
        exact haux Lshort hshort_half
      linarith
    have hLb_mu0 : 4 / 5 ≤ (Lb.map fun p => μ₀.prob fun x => decide (p.1.mem x)).sum := by
      rw [hsum_Lb μ₀]
      have hnot := μ₀.prob_not (fun x => decide (t.eval x = b))
      have heq : μ₀.prob (fun x => !decide (t.eval x = b)) =
          μ₀.prob (fun x => decide (t.eval x ≠ b)) := by
        congr 1; funext x; simp
      linarith
    have hsplit_Lb : (Lb.map fun p => μ₀.prob fun x => decide (p.1.mem x)).sum =
        (Lshort.map fun p => μ₀.prob fun x => decide (p.1.mem x)).sum +
          (Llong.map fun p => μ₀.prob fun x => decide (p.1.mem x)).sum := by
      rw [map_prob_sum_eq_expect_countP, map_prob_sum_eq_expect_countP,
        map_prob_sum_eq_expect_countP]
      have hsum_add : (fun x => ((Lb.countP fun p => decide (p.1.mem x) : ℕ) : ℚ)) =
          fun x => ((Lshort.countP fun p => decide (p.1.mem x) : ℕ) : ℚ) +
            ((Llong.countP fun p => decide (p.1.mem x) : ℕ) : ℚ) := by
        funext x
        have hc : Lb.countP (fun p => decide (p.1.mem x)) =
            Lshort.countP (fun p => decide (p.1.mem x)) +
              Llong.countP (fun p => decide (p.1.mem x)) :=
          countP_filter_split (fun p => decide (p.1.mem x))
            (fun p => decide ((relevantFixed dir p.1).card < m)) Lb
        exact_mod_cast hc
      rw [hsum_add]
      dsimp only [RatFinDist.expect]
      clear hsum_add hLb_mu0 hshort_mu0
      induction μ₀.entries with
      | nil => simp
      | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hlong_mu0 : 2 / 5 ≤ (Llong.map fun p => μ₀.prob fun x => decide (p.1.mem x)).sum := by
      linarith
    have hlong_ub : (Llong.map fun p => μ₀.prob fun x => decide (p.1.mem x)).sum ≤
        (Llong.length : ℚ) * κ := by
      have haux : ∀ ps : List (BoolSubcube n × Bool),
          (∀ p ∈ ps, μ₀.prob (fun x => decide (p.1.mem x)) ≤ κ) →
          (ps.map fun p => μ₀.prob fun x => decide (p.1.mem x)).sum ≤ (ps.length : ℚ) * κ := by
        intro ps hps
        induction ps with
        | nil => simp
        | cons q qs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have hq := hps q List.mem_cons_self
            have hqs := ih fun u hu => hps u (List.mem_cons_of_mem q hu)
            linarith
      refine haux Llong fun p hp => ?_
      have hcard : m ≤ (relevantFixed dir p.1).card := by
        have := (List.mem_filter.mp hp).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at this
        exact this
      exact hspr p.1 hcard
    have hLlong_pos : 0 < Llong.length := by
      by_contra h0
      have hz : Llong.length = 0 := by omega
      have hle : (2 / 5 : ℚ) ≤ 0 := by
        have h1 := hlong_mu0.trans hlong_ub
        simpa [hz] using h1
      norm_num at hle
    have hκ_nn : 0 ≤ κ := by
      have h1 : (2 / 5 : ℚ) ≤ (Llong.length : ℚ) * κ := hlong_mu0.trans hlong_ub
      have hlen_pos : (0 : ℚ) < Llong.length := by exact_mod_cast hLlong_pos
      nlinarith
    have hlen_le : Llong.length ≤ rSizeDT f (1 / 10) (by norm_num) := by
      have h1 : Llong.length ≤ Lb.length := List.length_filter_le _ _
      have h2 : Lb.length ≤ L.length := List.length_filter_le _ _
      have h3 : L.length = dtLeaves t := dtLeafSubcubes_length c0 t
      omega
    have hlen_leQ : (Llong.length : ℚ) ≤ (rSizeDT f (1 / 10) (by norm_num) : ℚ) := by
      exact_mod_cast hlen_le
    have hmul : (Llong.length : ℚ) * κ ≤ (rSizeDT f (1 / 10) (by norm_num) : ℚ) * κ :=
      mul_le_mul_of_nonneg_right hlen_leQ hκ_nn
    exact hlong_mu0.trans (hlong_ub.trans hmul)

/-- **Theorem A.7 (Unpolarized & Directional Spreadness–Sensitivity Template):**
If `μ` is `(ℓ, b)`-sensitive and `(⌈ℓ / 2⌉, κ)`-spread (or `(ℓ, b, c)`-sensitive and
`(⌈ℓ / 2⌉, κ, c)`-spread), then `2 / 5 ≤ RSize^{dt}_{1/10}(f) · κ`. -/
theorem thm_a_7_spread_sensitive_size_lb {n : ℕ} (f : Assignment n → Bool)
    (μ : RatFinDist (Assignment n)) (ℓ : ℕ) (b : Bool) (κ : ℚ) :
    (IsSensitive μ ℓ b f → IsSpread μ ((ℓ + 1) / 2) κ →
      (2 / 5 : ℚ) ≤ (rSizeDT f (1 / 10) (by norm_num) : ℚ) * κ) ∧
    (∀ c : Bool, IsDirSensitive μ c ℓ b f → IsDirSpread μ c ((ℓ + 1) / 2) κ →
      (2 / 5 : ℚ) ≤ (rSizeDT f (1 / 10) (by norm_num) : ℚ) * κ) := by
  refine ⟨fun h1 h2 => thm_a_7_core f μ none ℓ b κ h1 h2,
    fun c h1 h2 => thm_a_7_core f μ (some c) ℓ b κ h1 h2⟩

/-- Hamming weight of `x : Assignment n`. -/
def hammingWeight {n : ℕ} (x : Assignment n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Canonical assignment of Hamming weight `min k n` (prefix of `k` ones). -/
def weightAssign (n k : ℕ) : Assignment n :=
  fun i => decide (i.1 < k)

/-- Hamming weight of `weightAssign n k` equals `k` when `k ≤ n`. -/
theorem hammingWeight_weightAssign {n k : ℕ} (hk : k ≤ n) :
    hammingWeight (weightAssign n k) = k := by
  have hbij : Finset.filter (fun i : Fin n => weightAssign n k i = true) Finset.univ =
      (Finset.range k).attach.map ⟨fun i => ⟨i.1, (Finset.mem_range.mp i.2).trans_le hk⟩,
        fun a b h => by simpa [Fin.ext_iff] using h⟩ := by
    ext i
    simp only [weightAssign, Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, true_and,
      Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists,
      Finset.mem_range]
    exact ⟨fun hik => ⟨i.1, hik, rfl⟩, fun ⟨j, hj, hji⟩ => by cases hji; exact hj⟩
  dsimp only [hammingWeight]
  rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Symmetric Boolean function predicate (`f` depends only on Hamming weight). -/
def IsSymmetricBool {n : ℕ} (f : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, hammingWeight x = hammingWeight y → f x = f y

/-- Permutation invariance predicate (`f (x ∘ σ) = f x` for all `σ : Fin n ≃ Fin n`). -/
def IsPermInvariant {n : ℕ} (f : Assignment n → Bool) : Prop :=
  ∀ (σ : Fin n ≃ Fin n) (x : Assignment n), f (fun i => x (σ i)) = f x

/-- Permutation invariance is equivalent to Hamming-weight dependence (`Definition A.8`). -/
theorem isPermInvariant_iff_isSymmetricBool {n : ℕ} (f : Assignment n → Bool) :
    IsPermInvariant f ↔ IsSymmetricBool f := by
  classical
  constructor
  · intro hp x y hxy
    let Tx := Finset.univ.filter fun i : Fin n => x i = true
    let Ty := Finset.univ.filter fun i : Fin n => y i = true
    let Fx := Finset.univ \ Tx
    let Fy := Finset.univ \ Ty
    have hcT : Fintype.card {i : Fin n // i ∈ Tx} = Fintype.card {i : Fin n // i ∈ Ty} := by
      simp only [Fintype.card_coe]; exact hxy
    have hcFx : Fx.card = n - Tx.card := by
      simpa [Fx] using Finset.card_sdiff_of_subset (Finset.subset_univ Tx)
    have hcFy : Fy.card = n - Ty.card := by
      simpa [Fy] using Finset.card_sdiff_of_subset (Finset.subset_univ Ty)
    have hcF : Fintype.card {i : Fin n // i ∈ Fx} = Fintype.card {i : Fin n // i ∈ Fy} := by
      simp only [Fintype.card_coe, hcFx, hcFy]
      have : Tx.card = Ty.card := hxy
      omega
    let eT : {i : Fin n // i ∈ Tx} ≃ {i : Fin n // i ∈ Ty} := Fintype.equivOfCardEq hcT
    let eF : {i : Fin n // i ∈ Fx} ≃ {i : Fin n // i ∈ Fy} := Fintype.equivOfCardEq hcF
    let sX : Fin n ≃ {i : Fin n // i ∈ Tx} ⊕ {i : Fin n // i ∈ Fx} :=
      { toFun := fun i => if hi : i ∈ Tx then Sum.inl ⟨i, hi⟩
          else Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun i => by by_cases hi : i ∈ Tx <;> simp [hi]
        right_inv := fun u => by
          rcases u with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ Tx := (Finset.mem_sdiff.mp hi).2
            simp [hni] }
    let sY : Fin n ≃ {i : Fin n // i ∈ Ty} ⊕ {i : Fin n // i ∈ Fy} :=
      { toFun := fun i => if hi : i ∈ Ty then Sum.inl ⟨i, hi⟩
          else Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun i => by by_cases hi : i ∈ Ty <;> simp [hi]
        right_inv := fun u => by
          rcases u with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ Ty := (Finset.mem_sdiff.mp hi).2
            simp [hni] }
    let σ : Fin n ≃ Fin n := (sX.trans (Equiv.sumCongr eT eF)).trans sY.symm
    have hyx : ∀ i : Fin n, y (σ i) = x i := fun i => by
      dsimp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply, sX]
      by_cases hi : i ∈ Tx
      · have hsx : sX i = Sum.inl ⟨i, hi⟩ := dite_eq_left hi
        change y (sY.symm ((Equiv.sumCongr eT eF) (sX i))) = x i
        rw [hsx, Equiv.sumCongr_apply, Sum.map_inl]
        have hxi : x i = true := (Finset.mem_filter.mp hi).2
        have hyj : y (sY.symm (Sum.inl (eT ⟨i, hi⟩))) = true := by
          have := (eT ⟨i, hi⟩).2
          exact (Finset.mem_filter.mp this).2
        rw [hxi, hyj]
      · have hsx : sX i = Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩ :=
          dite_eq_right hi
        change y (sY.symm ((Equiv.sumCongr eT eF) (sX i))) = x i
        rw [hsx, Equiv.sumCongr_apply, Sum.map_inr]
        have hxi : x i = false := Bool.eq_false_iff.mpr fun ht =>
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        have hyj : y (sY.symm (Sum.inr (eF ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩))) =
            false := by
          have hnin := (Finset.mem_sdiff.mp (eF ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).2).2
          exact Bool.eq_false_iff.mpr fun ht => hnin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        rw [hxi, hyj]
    have hfx : f x = f (fun i => y (σ i)) := congrArg f (funext fun i => (hyx i).symm)
    exact hfx.trans (hp σ y)
  · intro hs σ x
    refine hs (fun i => x (σ i)) x ?_
    dsimp only [hammingWeight]
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i j _ _ hij; exact σ.injective hij
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, by simp⟩

private theorem choose_sub_mul_pow_le (n m k : ℕ) :
    (Nat.choose (n - m) k : ℚ) * (n : ℚ) ^ k ≤ ((n - m : ℕ) : ℚ) ^ k * (Nat.choose n k : ℚ) := by
  by_cases hkn : k ≤ n - m
  · have hkn' : k ≤ n := hkn.trans (Nat.sub_le n m)
    have hmul : ∀ a b : ℕ, b ≤ a → a ≤ n →
        (Nat.descFactorial (n - m) b : ℚ) * (n : ℚ) ^ b ≤
          ((n - m : ℕ) : ℚ) ^ b * (Nat.descFactorial n b : ℚ) := fun a b hba han => by
      clear hkn hkn' hba han
      induction b with
      | zero => simp
      | succ b ih =>
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ']
          push_cast
          by_cases hbnm : n - m ≤ b
          · have h0 : n - m - b = 0 := Nat.sub_eq_zero_of_le hbnm
            simp only [h0, Nat.cast_zero, zero_mul, mul_zero]
            positivity
          · have hstep : ((n - m - b : ℕ) : ℚ) * (n : ℚ) ≤ ((n - m : ℕ) : ℚ) * ((n - b : ℕ) : ℚ) := by
              have hb1 : b ≤ n - m := by omega
              have hb2 : b ≤ n := hb1.trans (Nat.sub_le n m)
              rw [Nat.cast_sub hb1, Nat.cast_sub hb2]
              have hle : ((n - m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.sub_le n m
              nlinarith [show (0 : ℚ) ≤ (b : ℚ) by positivity]
            have hnn1 : 0 ≤ (Nat.descFactorial (n - m) b : ℚ) * (n : ℚ) ^ b := by positivity
            have hnn2 : 0 ≤ ((n - m : ℕ) : ℚ) * ((n - b : ℕ) : ℚ) := by positivity
            calc ((n - m - b : ℕ) : ℚ) * (Nat.descFactorial (n - m) b : ℚ) *
                  ((n : ℚ) * (n : ℚ) ^ b)
                = (((n - m - b : ℕ) : ℚ) * (n : ℚ)) *
                    ((Nat.descFactorial (n - m) b : ℚ) * (n : ℚ) ^ b) := by ring
              _ ≤ (((n - m : ℕ) : ℚ) * ((n - b : ℕ) : ℚ)) *
                    (((n - m : ℕ) : ℚ) ^ b * (Nat.descFactorial n b : ℚ)) :=
                  mul_le_mul hstep ih hnn1 hnn2
              _ = ((n - m : ℕ) : ℚ) * ((n - m : ℕ) : ℚ) ^ b *
                    (((n - b : ℕ) : ℚ) * (Nat.descFactorial n b : ℚ)) := by ring
    have hdesc := hmul k k (le_refl k) hkn'
    have hfact : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hc1 : (Nat.choose (n - m) k : ℚ) = (Nat.descFactorial (n - m) k : ℚ) / Nat.factorial k := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      have hdvd := Nat.factorial_dvd_descFactorial (n - m) k
      exact_mod_cast Nat.cast_div hdvd hfact
    have hc2 : (Nat.choose n k : ℚ) = (Nat.descFactorial n k : ℚ) / Nat.factorial k := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      have hdvd := Nat.factorial_dvd_descFactorial n k
      exact_mod_cast Nat.cast_div hdvd hfact
    rw [hc1, hc2]
    have hpos : (0 : ℚ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
    field_simp [hpos.ne']
    exact hdesc
  · have hz : Nat.choose (n - m) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hz]
    positivity

private theorem pairwise_singleton_disjoint_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → (l.map fun i => ({i} : Finset α)).Pairwise Disjoint
  | [], _ => List.Pairwise.nil
  | i :: rs, hnd => by
      obtain ⟨hi, hrs⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun B hB => ?_, pairwise_singleton_disjoint_of_nodup hrs⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
      have hne : i ≠ j := fun heq => hi (heq ▸ hj)
      simp [hne]

/-- **Theorem A.9 (Symmetric Functions Size Lower Bound):**
If `f` is symmetric and `f_k ≠ f_{k + 1}` for some `k ≤ n / 2`, then
`RSize^{dt}_{1/10}(f) ≥ (2 / 5) · (4 / 3)^k` and `RSize^{dt}_{1/10}(f) ≥ (2 / 5) · (2n / (n + k))^k`. -/
theorem thm_a_9_symmetric_dt_size_lb {n k : ℕ} (f : Assignment n → Bool)
    (hsym : IsSymmetricBool f) (hk : k ≤ n / 2)
    (hflip : f (weightAssign n k) ≠ f (weightAssign n (k + 1))) :
    (2 / 5 : ℚ) * (4 / 3 : ℚ) ^ k ≤ (rSizeDT f (1 / 10) (by norm_num) : ℚ) ∧
    (1 ≤ n → (2 / 5 : ℚ) * ((2 * (n : ℚ)) / ((n : ℚ) + k)) ^ k ≤
      (rSizeDT f (1 / 10) (by norm_num) : ℚ)) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hk0 : k = 0 := by omega
    subst hk0
    have hxy : weightAssign 0 0 = weightAssign 0 1 := funext fun i => Fin.elim0 i
    exact False.elim (hflip (congrArg f hxy))
  · have hkn : k ≤ n := by omega
    have hk1n : k + 1 ≤ n := by omega
    let W : Finset (Assignment n) := Finset.univ.filter fun x => hammingWeight x = k
    have hW_ne : W.Nonempty := ⟨weightAssign n k, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hammingWeight_weightAssign hkn⟩⟩
    have hW_card : W.card = Nat.choose n k := by
      have heq : W.card = (Finset.univ.powersetCard k : Finset (Finset (Fin n))).card := by
        refine Finset.card_bij (fun x _ => Finset.univ.filter fun i => x i = true) ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x _ y _ hxy
          funext i
          have hm := congrArg (fun S => i ∈ S) hxy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          cases hx : x i <;> cases hy : y i <;> simp_all
        · intro S hS
          refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only [hammingWeight]
            have hSsub := (Finset.mem_powersetCard.mp hS).2
            rw [← hSsub]
            congr 1; ext i; simp
          · ext i; simp
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    let μ₀ : RatFinDist (Assignment n) := unifFinsetRatFinDist W hW_ne
    let m := (n - k + 1) / 2
    let κ : ℚ := ((n + k : ℚ) / (2 * n)) ^ k
    have hsens : IsDirSensitive μ₀ false (n - k) (f (weightAssign n k)) f := by
      intro x hx
      have hxW : x ∈ W := by
        by_contra hnx
        have hz : μ₀.prob (fun y => decide (y = x)) = 0 := by
          rw [prob_unifFinsetRatFinDist]
          have hfe : (W.filter fun a => decide (a = x) = true) = ∅ := by
            ext y; simp only [Finset.mem_filter, decide_eq_true_eq, Finset.notMem_empty, iff_false,
              not_and]; rintro hy rfl; exact hnx hy
          rw [hfe, Finset.card_empty]; simp
        dsimp only [inSupportRat] at hx
        linarith
      have hwx : hammingWeight x = k := (Finset.mem_filter.mp hxW).2
      have hfx : f x = f (weightAssign n k) := hsym x _ (hwx.trans (hammingWeight_weightAssign hkn).symm)
      refine ⟨hfx, ?_⟩
      let zeroCoords : List (Fin n) := (Finset.univ.filter fun i : Fin n => x i = false).toList
      have hzero_len : zeroCoords.length = n - k := by
        dsimp only [zeroCoords]
        rw [Finset.length_toList]
        have hcomp : Finset.filter (fun i : Fin n => x i = false) Finset.univ =
            Finset.univ \ Finset.filter (fun i : Fin n => x i = true) Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          cases x i <;> decide
        rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
        dsimp only [hammingWeight] at hwx; omega
      refine ⟨zeroCoords.map (fun i => ({i} : Finset (Fin n))), ?_, ?_, ?_⟩
      · simp [hzero_len]
      · exact pairwise_singleton_disjoint_of_nodup (Finset.nodup_toList _)
      · intro B hB
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
        have hxi : x i = false := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
        have hwt1 : hammingWeight (flipBlock x {i}) = k + 1 := by
          have hsub : Finset.filter (fun j : Fin n => flipBlock x {i} j = true) Finset.univ =
              insert i (Finset.filter (fun j : Fin n => x j = true) Finset.univ) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flipBlock]
            by_cases hji : j = i
            · subst hji; simp [hxi]
            · simp [hji]
          have hi_nt : i ∉ Finset.filter (fun j : Fin n => x j = true) Finset.univ := by
            simp [hxi]
          dsimp only [hammingWeight]
          rw [hsub, Finset.card_insert_of_notMem hi_nt]
          dsimp only [hammingWeight] at hwx; omega
        refine ⟨?_, fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hxi⟩
        dsimp only [IsSensBlock]
        have hf1 : f (flipBlock x {i}) = f (weightAssign n (k + 1)) :=
          hsym _ _ (hwt1.trans (hammingWeight_weightAssign hk1n).symm)
        rw [hf1, hfx]; exact hflip.symm
    have hspr : IsDirSpread μ₀ false m κ := by
      intro c hcm
      rw [prob_unifFinsetRatFinDist]
      have hcard_le : (W.filter fun x => decide (c.mem x) = true).card ≤
          Nat.choose (n - m) k := by
        have h1 : (W.filter fun x => decide (c.mem x) = true).card ≤
            ((Finset.univ \ subcubeDirFixed c false).powersetCard k).card := by
          refine Finset.card_le_card_of_injOn (fun x => Finset.univ.filter fun i => x i = true)
            ?_ ?_
          · intro x hx
            obtain ⟨hxW, hxc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
            have hmem : c.mem x := by simpa using hxc
            refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
              ⟨fun i hi => ?_, (Finset.mem_filter.mp hxW).2⟩)
            have hxi : x i = true := (Finset.mem_filter.mp hi).2
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hif => ?_⟩
            have hcf := Finset.mem_filter.mp hif
            have := (BoolSubcube.mem_iff c x).mp hmem i hcf.1
            rw [hcf.2, hxi] at this; cases this
          · intro x _ y _ hxy
            funext i
            have hm := congrArg (fun S => i ∈ S) hxy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            cases hx : x i <;> cases hy : y i <;> simp_all
        have h2 : ((Finset.univ \ subcubeDirFixed c false).powersetCard k).card =
            Nat.choose (n - subcubeDirCodim c false) k := by
          rw [Finset.card_powersetCard,
            Finset.card_sdiff_of_subset (Finset.subset_univ (subcubeDirFixed c false)),
            Finset.card_univ, Fintype.card_fin]
          rfl
        have hcm' : m ≤ subcubeDirCodim c false := hcm
        have hsub : n - subcubeDirCodim c false ≤ n - m := Nat.sub_le_sub_left hcm' n
        exact h1.trans (h2 ▸ Nat.choose_le_choose k hsub)
      rw [hW_card]
      have hnum : ((W.filter fun x => decide (c.mem x) = true).card : ℚ) ≤
          (Nat.choose (n - m) k : ℚ) := by exact_mod_cast hcard_le
      have hWpos : (0 : ℚ) < (Nat.choose n k : ℚ) := by
        exact_mod_cast Nat.choose_pos hkn
      have hdiv1 : ((W.filter fun x => decide (c.mem x) = true).card : ℚ) / (Nat.choose n k : ℚ) ≤
          (Nat.choose (n - m) k : ℚ) / (Nat.choose n k : ℚ) :=
        div_le_div_of_nonneg_right hnum hWpos.le
      have hdiv2 : (Nat.choose (n - m) k : ℚ) / (Nat.choose n k : ℚ) ≤
          ((n - m : ℕ) : ℚ) ^ k / (n : ℚ) ^ k := by
        have hnpos : (0 : ℚ) < (n : ℚ) ^ k := by positivity
        rw [div_le_div_iff₀ hWpos hnpos]
        exact choose_sub_mul_pow_le n m k
      have hdiv3 : ((n - m : ℕ) : ℚ) ^ k / (n : ℚ) ^ k ≤ κ := by
        have hle_sub : ((n - m : ℕ) : ℚ) ≤ ((n + k : ℚ) / 2) := by
          have hmn : m ≤ n := by omega
          have hm2 : n - k ≤ 2 * m := by dsimp only [m]; omega
          have h1 : ((n - m : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) := Nat.cast_sub hmn
          have h2' : ((n - k : ℕ) : ℚ) ≤ 2 * (m : ℚ) := by exact_mod_cast hm2
          have h2 : (n : ℚ) - (k : ℚ) ≤ 2 * (m : ℚ) := by rwa [Nat.cast_sub hkn] at h2'
          linarith
        have hpow_le : ((n - m : ℕ) : ℚ) ^ k ≤ ((n + k : ℚ) / 2) ^ k :=
          pow_le_pow_left₀ (by positivity) hle_sub k
        have hnpos : (0 : ℚ) < (n : ℚ) ^ k := by positivity
        have hk_eq : ((n + k : ℚ) / 2) ^ k / (n : ℚ) ^ k = κ := by
          dsimp only [κ]
          rw [← div_pow]
          congr 1; ring
        exact (div_le_div_of_nonneg_right hpow_le hnpos.le).trans_eq hk_eq
      exact hdiv1.trans (hdiv2.trans hdiv3)
    have h7 := (thm_a_7_spread_sensitive_size_lb f μ₀ (n - k) (f (weightAssign n k)) κ).2
      false hsens hspr
    have hκpos : 0 < κ := by
      have h1 : (0 : ℚ) < (n : ℚ) + k := by exact_mod_cast (by omega : 0 < n + k)
      have h2 : (0 : ℚ) < 2 * (n : ℚ) := by exact_mod_cast (by omega : 0 < 2 * n)
      exact pow_pos (div_pos h1 h2) k
    have hbd_κ : (2 / 5 : ℚ) ≤ (rSizeDT f (1 / 10) (by norm_num) : ℚ) * κ := h7
    have hbd_pow : (2 / 5 : ℚ) * ((2 * (n : ℚ)) / ((n : ℚ) + k)) ^ k ≤
        (rSizeDT f (1 / 10) (by norm_num) : ℚ) := by
      have hinv : κ⁻¹ = ((2 * (n : ℚ)) / ((n : ℚ) + k)) ^ k := by
        dsimp only [κ]; rw [← inv_pow, inv_div]
      rw [← hinv, ← div_eq_mul_inv]
      exact (div_le_iff₀ hκpos).mpr hbd_κ
    have hbd_34 : (2 / 5 : ℚ) * (4 / 3 : ℚ) ^ k ≤
        (rSizeDT f (1 / 10) (by norm_num) : ℚ) := by
      have hge : (4 / 3 : ℚ) ^ k ≤ ((2 * (n : ℚ)) / ((n : ℚ) + k)) ^ k := by
        refine pow_le_pow_left₀ (by norm_num) ?_ k
        have h2kn : (2 * k : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 2 * k ≤ n)
        have hnk : (0 : ℚ) < (n : ℚ) + k := by exact_mod_cast (by omega : 0 < n + k)
        rw [div_le_div_iff₀ (by norm_num) hnk]
        linarith
      exact (mul_le_mul_of_nonneg_left hge (by norm_num)).trans hbd_pow
    exact ⟨hbd_34, fun _ => hbd_pow⟩

/-- Majority Boolean function `Maj_n(x) := decide (n / 2 < hammingWeight x)`. -/
def majBool {n : ℕ} (x : Assignment n) : Bool :=
  decide (n / 2 < hammingWeight x)

/-- **Corollary A.10 (`Maj_n` Randomized Size Lower Bound):**
`Maj_n` satisfies `(2 / 5) · (4 / 3)^{n / 2} ≤ RSize^{dt}_{1/10}(Maj_n)`. -/
theorem cor_a_10_majority_dt_size_lb (n : ℕ) :
    (2 / 5 : ℚ) * (4 / 3 : ℚ) ^ (n / 2) ≤
      (rSizeDT (majBool (n := n)) (1 / 10) (by norm_num) : ℚ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : (1 : ℚ) ≤ (rSizeDT (majBool (n := 0)) (1 / 10) (by norm_num) : ℚ) := by
      exact_mod_cast one_le_rSizeDT _ _ _
    have h0 : (2 / 5 : ℚ) * (4 / 3 : ℚ) ^ (0 / 2) = 2 / 5 := by norm_num
    linarith
  · have hsym : IsSymmetricBool (majBool (n := n)) := fun x y hxy => by simp [majBool, hxy]
    have hflip : majBool (weightAssign n (n / 2)) ≠ majBool (weightAssign n (n / 2 + 1)) := by
      have hw1 := hammingWeight_weightAssign (Nat.div_le_self n 2)
      have hw2 := hammingWeight_weightAssign (by omega : n / 2 + 1 ≤ n)
      simp only [majBool, hw1, hw2, ne_eq, decide_eq_decide]
      omega
    exact (thm_a_9_symmetric_dt_size_lb (majBool (n := n)) hsym (le_refl _) hflip).1

/-- Equality predicate `Eq_n(x, y) := (∀ i < n, x_i = y_i)` on `Assignment (n + n)`. -/
def eqBool {n : ℕ} (xy : Assignment (n + n)) : Bool :=
  decide (∀ i : Fin n, xy (Fin.castAdd n i) = xy (Fin.natAdd n i))

/-- **Theorem A.11 (`Eq_n` Randomized Size Lower Bound):**
`RSize^{dt}_{1/10}(Eq_n) ≥ (2 / 5) · 2^{⌈n / 2⌉}`. -/
theorem thm_a_11_eq_dt_size_lb (n : ℕ) :
    (2 / 5 : ℚ) * (2 : ℚ) ^ ((n + 1) / 2) ≤
      (rSizeDT (eqBool (n := n)) (1 / 10) (by norm_num) : ℚ) := by
  classical
  let dup : Assignment n → Assignment (n + n) :=
    fun x i => if h : i.1 < n then x ⟨i.1, h⟩ else x ⟨i.1 - n, by omega⟩
  have hdup_cast : ∀ (x : Assignment n) (i : Fin n), dup x (Fin.castAdd n i) = x i := by
    intro x i; dsimp only [dup, Fin.castAdd]; simp [i.isLt]
  have hdup_nat : ∀ (x : Assignment n) (i : Fin n), dup x (Fin.natAdd n i) = x i := by
    intro x i
    dsimp only [dup, Fin.natAdd]
    have hnot : ¬ (n + i.1 < n) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  let μ₁ : RatFinDist (Assignment (n + n)) := (unifAssignRatFinDist n).map dup
  let κ : ℚ := (1 / 2 : ℚ) ^ ((n + 1) / 2)
  have hsens : IsSensitive μ₁ (2 * n) true (eqBool (n := n)) := by
    intro xy hxy
    have hex : ∃ x : Assignment n, xy = dup x := by
      by_contra hno
      push Not at hno
      have hz : μ₁.prob (fun z => decide (z = xy)) = 0 := by
        dsimp only [μ₁, RatFinDist.prob, RatFinDist.expect, RatFinDist.map]
        rw [List.map_map]
        have h0 : ∀ L : List (ℚ × Assignment n),
            (L.map ((fun e : ℚ × Assignment (n + n) =>
              e.1 * if decide (e.2 = xy) = true then (1 : ℚ) else 0) ∘
              fun e => (e.1, dup e.2))).sum = 0 := fun L => by
          induction L with
          | nil => simp
          | cons e es ih =>
              simp only [List.map_cons, List.sum_cons, Function.comp_def] at ih ⊢
              rw [ih]
              have hne : dup e.2 ≠ xy := fun he => hno e.2 he.symm
              simp [hne]
        exact h0 _
      dsimp only [inSupportRat] at hxy
      linarith
    obtain ⟨x, rfl⟩ := hex
    have heq_t : eqBool (dup x) = true := by
      dsimp only [eqBool]
      rw [decide_eq_true_eq]
      intro i
      rw [hdup_cast, hdup_nat]
    refine ⟨heq_t, ?_⟩
    let coords : List (Fin (n + n)) := (Finset.univ : Finset (Fin (n + n))).toList
    refine ⟨coords.map fun j => ({j} : Finset (Fin (n + n))), ?_, ?_, ?_⟩
    · simp [coords, Finset.length_toList, Finset.card_univ, Fintype.card_fin]; omega
    · exact pairwise_singleton_disjoint_of_nodup (Finset.nodup_toList _)
    · intro B hB
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB
      refine ⟨?_, trivial⟩
      dsimp only [IsSensBlock]
      rw [heq_t, ne_eq]
      intro hall
      dsimp only [eqBool] at hall
      rw [decide_eq_true_eq] at hall
      by_cases hj : j.1 < n
      · let i : Fin n := ⟨j.1, hj⟩
        have hc : Fin.castAdd n i = j := Fin.ext rfl
        have hnat_ne : Fin.natAdd n i ≠ j := fun heq => by
          have := congrArg Fin.val heq
          dsimp only [Fin.natAdd, i] at this
          omega
        have h1 := hall i
        simp only [flipBlock, hc, Finset.mem_singleton, ↓reduceIte, hnat_ne] at h1
        rw [← hc, hdup_cast, hdup_nat] at h1
        exact (Bool.not_eq_self _).mp h1
      · let i : Fin n := ⟨j.1 - n, by omega⟩
        have hn_eq : Fin.natAdd n i = j := Fin.ext (by dsimp [Fin.natAdd, i]; omega)
        have hcast_ne : Fin.castAdd n i ≠ j := fun heq => by
          have := congrArg Fin.val heq
          simp [Fin.castAdd, i] at this
          omega
        have h1 := hall i
        simp only [flipBlock, hcast_ne, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte,
          hn_eq] at h1
        rw [← hn_eq, hdup_nat, hdup_cast] at h1
        exact (Bool.not_eq_self _).mp h1.symm
  have hspr : IsSpread μ₁ ((2 * n + 1) / 2) κ := by
    intro S hSn
    have hSn' : n ≤ S.fixed.card := by omega
    have hprob : μ₁.prob (fun xy => decide (S.mem xy)) =
        (unifAssignRatFinDist n).prob (fun x => decide (S.mem (dup x))) := by
      dsimp only [μ₁, RatFinDist.prob, RatFinDist.expect, RatFinDist.map]
      rw [List.map_map]; rfl
    rw [hprob]
    dsimp only [unifAssignRatFinDist]
    rw [prob_unifFinsetRatFinDist]
    let P : Finset (Fin n) := Finset.univ.filter fun i => Fin.castAdd n i ∈ S.fixed
    let Q : Finset (Fin n) := Finset.univ.filter fun i => Fin.natAdd n i ∈ S.fixed
    let U : Finset (Fin n) := P ∪ Q
    have hcov_S : S.fixed ⊆ P.image (Fin.castAdd n) ∪ Q.image (Fin.natAdd n) := by
      intro j hj
      by_cases hlt : j.1 < n
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, ?_, Fin.ext rfl⟩)
        have hjeq : Fin.castAdd n ⟨j.1, hlt⟩ = j := by ext; rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hjeq]; exact hj⟩
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j.1 - n, by omega⟩, ?_, ?_⟩)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hj_eq : Fin.natAdd n ⟨j.1 - n, by omega⟩ = j := by ext; simp; omega
          rw [hj_eq]; exact hj
        · ext; simp; omega
    have hPQ : S.fixed.card ≤ P.card + Q.card := by
      calc S.fixed.card
          ≤ (P.image (Fin.castAdd n) ∪ Q.image (Fin.natAdd n)).card := Finset.card_le_card hcov_S
        _ ≤ (P.image (Fin.castAdd n)).card + (Q.image (Fin.natAdd n)).card :=
            Finset.card_union_le _ _
        _ ≤ P.card + Q.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    have hU2 : S.fixed.card ≤ 2 * U.card := by
      have h1 : P.card ≤ U.card := Finset.card_le_card Finset.subset_union_left
      have h2 : Q.card ≤ U.card := Finset.card_le_card Finset.subset_union_right
      omega
    have hmU : (n + 1) / 2 ≤ U.card := by omega
    have hcard_univ : (Finset.univ : Finset (Assignment n)).card = 2 ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    by_cases hex : ∃ x0 : Assignment n, S.mem (dup x0)
    · obtain ⟨_, _⟩ := hex
      let V := Finset.univ \ U
      have hle_V : ((Finset.univ : Finset (Assignment n)).filter
          fun x => decide (S.mem (dup x)) = true).card ≤ 2 ^ (n - U.card) := by
        have hcard_V : Fintype.card (↥V → Bool) = 2 ^ (n - U.card) := by
          rw [Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ U),
            Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
        rw [← hcard_V, ← Finset.card_univ (α := ↥V → Bool)]
        refine Finset.card_le_card_of_injOn (fun x i => x i.1) (fun _ _ => Finset.mem_univ _) ?_
        intro x hx y hy hxy
        have hxm : S.mem (dup x) := by
          have := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          simpa using this
        have hym : S.mem (dup y) := by
          have := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
          simpa using this
        funext i
        by_cases hiU : i ∈ U
        · rcases Finset.mem_union.mp hiU with hiP | hiQ
          · have hiS := (Finset.mem_filter.mp hiP).2
            have hx1 := (BoolSubcube.mem_iff S (dup x)).mp hxm _ hiS
            have hy1 := (BoolSubcube.mem_iff S (dup y)).mp hym _ hiS
            rw [hdup_cast] at hx1 hy1
            exact hx1.trans hy1.symm
          · have hiS := (Finset.mem_filter.mp hiQ).2
            have hx1 := (BoolSubcube.mem_iff S (dup x)).mp hxm _ hiS
            have hy1 := (BoolSubcube.mem_iff S (dup y)).mp hym _ hiS
            rw [hdup_nat] at hx1 hy1
            exact hx1.trans hy1.symm
        · have hiV : i ∈ V := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiU⟩
          exact congrFun hxy ⟨i, hiV⟩
      rw [hcard_univ]
      have hle_Q :
          (((Finset.univ : Finset (Assignment n)).filter
            fun x => decide (S.mem (dup x)) = true).card : ℚ) / ((2 ^ n : ℕ) : ℚ) ≤
            ((2 ^ (n - U.card) : ℕ) : ℚ) / ((2 ^ n : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle_V) (by positivity)
      have hUn : U.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ U
      have hpow_eq : ((2 ^ (n - U.card) : ℕ) : ℚ) / ((2 ^ n : ℕ) : ℚ) = (1 / 2 : ℚ) ^ U.card := by
        have hsplit : 2 ^ n = 2 ^ U.card * 2 ^ (n - U.card) := by
          rw [← pow_add, Nat.add_sub_cancel' hUn]
        rw [hsplit, one_div, inv_pow]
        push_cast
        have hne1 : (2 : ℚ) ^ U.card ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ (n - U.card) ≠ 0 := by positivity
        field_simp [hne1, hne2]
      have hmono_p : (1 / 2 : ℚ) ^ U.card ≤ κ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hmU
      exact hle_Q.trans (hpow_eq ▸ hmono_p)
    · have hempty : (Finset.univ.filter fun x => decide (S.mem (dup x)) = true) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.notMem_empty, iff_false]
        exact fun h => hex ⟨x, h⟩
      rw [hempty, Finset.card_empty]
      simp only [Nat.cast_zero, zero_div]
      positivity
  have h7 := (thm_a_7_spread_sensitive_size_lb (eqBool (n := n)) μ₁ (2 * n) true κ).1 hsens hspr
  have hκpos : (0 : ℚ) < κ := by dsimp only [κ]; positivity
  have hinv : κ⁻¹ = (2 : ℚ) ^ ((n + 1) / 2) := by
    dsimp only [κ]; rw [← inv_pow]; simp
  rw [← hinv, ← div_eq_mul_inv]
  exact (div_le_iff₀ hκpos).mpr h7

end PNP.CDMRS22DecisionTreeSizeSimulationTheorem
