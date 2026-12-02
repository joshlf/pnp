/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ImperativeStackProgramCore
import PNP.HeytingFPBinaryBridge

/-!
# Soundness of Kristiansen–Niggl `μ = 0` (`FP`) Stack Programs

This module proves the soundness direction of Kristiansen & Niggl (*Theoretical Computer Science*
318(1–2):139–161, 2004, `doi:10.1016/j.tcs.2003.10.016`) for `μ = 0` programs:

1. **Polynomial Size & Step Bounds for `μ = 0` (`Section 1`):**
   Every stack program `P : StackStmt n` with `garlandMeasure P = 0` satisfies both the
   data-flow-indexed polynomial size invariant (`muZero_polyDFSpec`) and uniform polynomial
   total-length and step-count bounds (`muZero_totalStackLen_poly`, `muZero_steps_poly`).
2. **Constructive Compilation to `SProg` / `BinaryMachine` (`Section 2`):**
   Compiles arbitrary `StackStmt n` into `SProg (n + 4)` (`stackToSProg`) using one unary
   loop-frame stack and three auxiliary registers (`stackToSProg_runs_poly`), and derives
   `inStackMuZero_implies_bmPolyTimeFn` (`μ = 0 ⇒ BMPolyTimeFn`).

The `μ ≤ 1` (`ELEMENTARY`) bounds, `inStackMuOne_implies_bmElementaryFn`, and strict separation
`μ = 0 ⊊ μ = 1` live in `PNP.ImperativeGarlandICCAtlas`.
-/

set_option autoImplicit false

namespace PNP.KristiansenNigglSoundness

open PNP.BinaryMachine
open PNP.ImperativeStackPrograms
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Polynomial Size & Step Bounds for `garlandMeasure P = 0` -/

/-- Sum of stack lengths of all registers `i` with unit weight `(M i j == .one)`. -/
def linSum {n : Nat} (M : DFMatrix n) (j : Fin n) (s : StackState n) : Nat :=
  ((List.finRange n).map fun i => if M i j == .one then (s i).length else 0).sum

/-- Sum of stack lengths of all registers `i` with `inf` weight `(M i j == .inf)`. -/
def polySum {n : Nat} (M : DFMatrix n) (j : Fin n) (s : StackState n) : Nat :=
  ((List.finRange n).map fun i => if M i j == .inf then (s i).length else 0).sum

/-- Concrete polynomial-data-flow witness for `StackStmt n`:
register outputs respect `(dfAnalyze P).mat` and `(dfAnalyze P).constPush`, and total step count
is polynomially bounded in `totalStackLen s`. -/
structure PolyDFWitness {n : Nat} (P : StackStmt n) : Type where
  -- Coefficient of the per-register polynomial term.
  cOut : Nat
  -- Degree of the per-register polynomial term.
  dOut : Nat
  -- Additive constant term when `constPush j = true`.
  kConst : Nat
  -- Coefficient of the total step bound.
  cStep : Nat
  -- Degree of the total step bound.
  dStep : Nat
  -- Register-by-register data-flow size bound.
  out_le : ∀ (s : StackState n) (j : Fin n),
    let df := dfAnalyze P
    (evalStackStmt P s j).length ≤
      linSum df.mat j s +
      polySum df.mat j s * (cOut * (polySum df.mat j s + 1) ^ dOut) +
      (if df.constPush j then kConst else 0)
  -- Uniform polynomial step bound.
  step_le : ∀ s : StackState n,
    evalStackSteps P s ≤ cStep * (totalStackLen s + 1) ^ dStep

/-- Existence of a polynomial-data-flow witness for `P`. -/
def PolyDFSpec {n : Nat} (P : StackStmt n) : Prop := Nonempty (PolyDFWitness P)

/-- Any element `f j` is bounded above by the sum over `List.finRange n`. -/
theorem list_sum_le_of_mem_finRange {n : Nat} (j : Fin n) (f : Fin n → Nat) :
    f j ≤ ((List.finRange n).map f).sum := by
  have hmem : f j ∈ (List.finRange n).map f := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  generalize (List.finRange n).map f = ys at hmem ⊢
  induction ys with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | hxs
      · omega
      · exact Nat.le_trans (ih hxs) (Nat.le_add_left _ _)

private theorem sum_finRange_le_total {n : Nat} (f : Fin n → Nat) (s : StackState n)
    (hf : ∀ i, f i ≤ (s i).length) :
    ((List.finRange n).map f).sum ≤ totalStackLen s := by
  unfold totalStackLen
  induction List.finRange n with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hf x) ih

private theorem sum_list_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (hfg : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hfg x List.mem_cons_self)
        (ih fun y hy => hfg y (List.mem_cons_of_mem x hy))

/-- Pointwise monotonicity of sums over `List.finRange n`. -/
theorem sum_finRange_map_le {n : Nat} (f g : Fin n → Nat)
    (hfg : ∀ i, f i ≤ g i) :
    ((List.finRange n).map f).sum ≤ ((List.finRange n).map g).sum :=
  sum_list_map_le (List.finRange n) f g fun i _ => hfg i

/-- Distributivity of `List.sum` over pointwise addition. -/
theorem sum_list_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem sum_list_map_mul_const {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map (fun i => c * f i)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- Sum of a constant function over a list equals `xs.length * v`. -/
theorem sum_list_const_eq {α : Type} (xs : List α) (v : Nat) :
    (xs.map (fun _ => v)).sum = xs.length * v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
      omega

private theorem sum_list_single_ite {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (j : α) (hj : j ∈ xs) (v : Nat) :
    (xs.map fun i => if i = j then v else 0).sum = v := by
  induction xs with
  | nil => cases hj
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hnd_xs := (List.nodup_cons.mp hnd).2
      rcases List.mem_cons.mp hj with hxj | hmem
      · subst x
        have hz : (xs.map fun i => if i = j then v else 0) = xs.map fun _ => 0 :=
          List.map_congr_left fun y hy => by
            by_cases hyj : y = j
            · exact absurd (hyj ▸ hy) hnot
            · simp [hyj]
        simp [hz]
      · have hne : x ≠ j := fun hxj => hnot (hxj ▸ hmem)
        simp only [hne, ↓reduceIte, Nat.zero_add]
        exact ih hnd_xs hmem

private theorem sum_finRange_single_ite {n : Nat} (j : Fin n) (v : Nat) :
    ((List.finRange n).map fun i => if i = j then v else 0).sum = v :=
  sum_list_single_ite (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j) v

/-- Sum of a conditional constant `≤ k` over `List.finRange n` is `≤ n * k`. -/
theorem sum_finRange_const_le {n : Nat} (k : Nat) (p : Fin n → Bool) :
    ((List.finRange n).map (fun i => if p i then k else 0)).sum ≤ n * k := by
  have h1 : ((List.finRange n).map (fun i => if p i then k else 0)).sum ≤
      ((List.finRange n).map (fun _ => k)).sum :=
    sum_finRange_map_le _ _ fun i => by cases p i <;> simp
  have h2 : ((List.finRange n).map (fun _ : Fin n => k)).sum = n * k := by
    rw [sum_list_const_eq, List.length_finRange]
  exact Nat.le_trans h1 (le_of_eq h2)

private theorem sum_list_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      symm
      change (ys.map fun _ => 0).sum = 0
      rw [sum_list_const_eq, Nat.mul_zero]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← sum_list_map_add]

private theorem list_countP_le_one_of_nodup {α : Type} (xs : List α) (hnd : xs.Nodup)
    (p : α → Bool) (huniq : ∀ a ∈ xs, ∀ b ∈ xs, p a = true → p b = true → a = b) :
    xs.countP p ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.countP_cons]
      have hnd_xs := (List.nodup_cons.mp hnd).2
      have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
      have ih' := ih hnd_xs fun a ha b hb =>
        huniq a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)
      cases hpx : p x
      · simpa using ih'
      · have hzero : xs.countP p = 0 := by
          rw [List.countP_eq_zero]
          intro y hy hpy
          have hyx : y = x := huniq y (List.mem_cons_of_mem x hy) x List.mem_cons_self hpy hpx
          exact hnot (hyx ▸ hy)
        simp [hzero]

/-- Every `linSum` is bounded by `totalStackLen`. -/
theorem linSum_le_total {n : Nat} (M : DFMatrix n) (j : Fin n) (s : StackState n) :
    linSum M j s ≤ totalStackLen s :=
  sum_finRange_le_total _ s fun i => by by_cases h : (M i j == .one) <;> simp [h]

/-- Every `polySum` is bounded by `totalStackLen`. -/
theorem polySum_le_total {n : Nat} (M : DFMatrix n) (j : Fin n) (s : StackState n) :
    polySum M j s ≤ totalStackLen s :=
  sum_finRange_le_total _ s fun i => by by_cases h : (M i j == .inf) <;> simp [h]

private theorem linSum_add_polySum_le_total {n : Nat} (M : DFMatrix n) (j : Fin n)
    (s : StackState n) :
    linSum M j s + polySum M j s ≤ totalStackLen s := by
  unfold linSum polySum
  rw [← sum_list_map_add]
  exact sum_finRange_le_total _ s fun i => by
    cases M i j <;> simp

/-- Monotonicity of `x * (a * (x + 1) ^ d)` in `x`. -/
theorem poly_mono_eval {a d x y : Nat} (hxy : x ≤ y) :
    x * (a * (x + 1) ^ d) ≤ y * (a * (y + 1) ^ d) :=
  Nat.mul_le_mul hxy (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.add_le_add_right hxy 1) d))

/-- Extract a uniform polynomial bound on `totalStackLen (evalStackStmt P s)` from `PolyDFWitness P`. -/
theorem polyDFWitness_totalStackLen_le {n : Nat} {P : StackStmt n} (h : PolyDFWitness P) :
    ∃ c d : Nat, ∀ s : StackState n,
      totalStackLen (evalStackStmt P s) ≤ c * (totalStackLen s + 1) ^ d := by
  refine ⟨n * (1 + h.cOut + h.kConst + 1), h.dOut + 1, fun s => ?_⟩
  unfold totalStackLen
  have hle : ∀ j : Fin n,
      (evalStackStmt P s j).length ≤
        (1 + h.cOut + h.kConst + 1) * (totalStackLen s + 1) ^ (h.dOut + 1) := by
    intro j
    have hout := h.out_le s j
    have hL := linSum_le_total (dfAnalyze P).mat j s
    have hP := polySum_le_total (dfAnalyze P).mat j s
    set T := totalStackLen s
    have hpow1 : 1 ≤ (T + 1) ^ (h.dOut + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hT_le : T ≤ (T + 1) ^ (h.dOut + 1) :=
      Nat.le_trans (Nat.le_succ T) (Nat.le_self_pow (Nat.succ_ne_zero _) (T + 1))
    have hlin : linSum (dfAnalyze P).mat j s ≤ 1 * (T + 1) ^ (h.dOut + 1) := by
      simpa using Nat.le_trans hL hT_le
    have hpoly :
        polySum (dfAnalyze P).mat j s * (h.cOut * (polySum (dfAnalyze P).mat j s + 1) ^ h.dOut) ≤
          h.cOut * (T + 1) ^ (h.dOut + 1) := by
      calc polySum (dfAnalyze P).mat j s * (h.cOut * (polySum (dfAnalyze P).mat j s + 1) ^ h.dOut)
          ≤ T * (h.cOut * (T + 1) ^ h.dOut) := poly_mono_eval hP
        _ ≤ (T + 1) * (h.cOut * (T + 1) ^ h.dOut) :=
            Nat.mul_le_mul_right _ (Nat.le_succ T)
        _ = h.cOut * (T + 1) ^ (h.dOut + 1) := by
            rw [Nat.pow_succ]; ac_rfl
    have hk : (if (dfAnalyze P).constPush j then h.kConst else 0) ≤
        h.kConst * (T + 1) ^ (h.dOut + 1) := by
      by_cases hc : (dfAnalyze P).constPush j = true
      · simp only [hc, ↓reduceIte]
        exact Nat.le_mul_of_pos_right h.kConst hpow1
      · simp [hc]
    have hsum : (evalStackStmt P s j).length ≤
        (1 + h.cOut + h.kConst) * (T + 1) ^ (h.dOut + 1) := by
      have hmul : (1 + h.cOut + h.kConst) * (T + 1) ^ (h.dOut + 1) =
          1 * (T + 1) ^ (h.dOut + 1) + h.cOut * (T + 1) ^ (h.dOut + 1) +
            h.kConst * (T + 1) ^ (h.dOut + 1) := by
        simp only [Nat.add_mul]
      omega
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by omega))
  calc ((List.finRange n).map fun i => (evalStackStmt P s i).length).sum
      ≤ ((List.finRange n).map fun _ =>
          (1 + h.cOut + h.kConst + 1) * (totalStackLen s + 1) ^ (h.dOut + 1)).sum :=
        sum_finRange_map_le _ _ hle
    _ = n * ((1 + h.cOut + h.kConst + 1) * (totalStackLen s + 1) ^ (h.dOut + 1)) := by
        rw [sum_list_const_eq, List.length_finRange]
    _ = n * (1 + h.cOut + h.kConst + 1) * (totalStackLen s + 1) ^ (h.dOut + 1) := by
        rw [Nat.mul_assoc]

/-- `PolyDFSpec` for `StackStmt.nop`. -/
theorem polyDF_nop {n : Nat} : PolyDFSpec (.nop : StackStmt n) := ⟨⟨0, 0, 0, 1, 0, fun s j => by
    have hle : (s j).length ≤ linSum idMatrix j s := by
      unfold linSum
      simpa [idMatrix] using list_sum_le_of_mem_finRange j
        (fun i => if idMatrix i j == .one then (s i).length else 0)
    simpa [evalStackStmt, dfAnalyze] using hle,
  fun _ => by simp [evalStackSteps, evalStackWithSteps]⟩⟩

/-- `PolyDFSpec` for `StackStmt.nil`. -/
theorem polyDF_nil {n : Nat} (r : Fin n) : PolyDFSpec (.nil r : StackStmt n) := ⟨⟨0, 0, 0, 1, 0,
  fun s j => by
    by_cases hjr : j = r
    · subst hjr; simp [evalStackStmt]
    · have hle : (s j).length ≤ linSum (nilMatrix r) j s := by
        unfold linSum
        simpa [nilMatrix, hjr] using list_sum_le_of_mem_finRange j
          (fun i => if nilMatrix r i j == .one then (s i).length else 0)
      simpa [evalStackStmt, updateStack_ne _ hjr, dfAnalyze] using hle,
  fun _ => by simp [evalStackSteps, evalStackWithSteps]⟩⟩

/-- `PolyDFSpec` for `StackStmt.push`. -/
theorem polyDF_push {n : Nat} (r : Fin n) (b : Bool) :
    PolyDFSpec (.push r b : StackStmt n) := ⟨⟨0, 0, 1, 1, 0,
  fun s j => by
    have hlin : (s j).length ≤ linSum idMatrix j s := by
      unfold linSum
      simpa [idMatrix] using list_sum_le_of_mem_finRange j
        (fun i => if idMatrix i j == .one then (s i).length else 0)
    by_cases hjr : j = r
    · subst hjr
      simp only [evalStackStmt, updateStack_self, List.length_cons, dfAnalyze, beq_self_eq_true,
        ↓reduceIte]
      omega
    · simp only [evalStackStmt, updateStack_ne _ hjr, dfAnalyze, beq_iff_eq, hjr, ↓reduceIte]
      omega,
  fun _ => by simp [evalStackSteps, evalStackWithSteps]⟩⟩

/-- `PolyDFSpec` for `StackStmt.pop`. -/
theorem polyDF_pop {n : Nat} (r : Fin n) : PolyDFSpec (.pop r : StackStmt n) := ⟨⟨0, 0, 0, 1, 0,
  fun s j => by
    have hlin : (s j).length ≤ linSum idMatrix j s := by
      unfold linSum
      simpa [idMatrix] using list_sum_le_of_mem_finRange j
        (fun i => if idMatrix i j == .one then (s i).length else 0)
    have hlen : (evalStackStmt (.pop r) s j).length ≤ (s j).length := by
      by_cases hjr : j = r
      · subst hjr; simp [evalStackStmt]
      · simp [evalStackStmt, hjr]
    simp only [dfAnalyze, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact Nat.le_trans hlen (Nat.le_trans hlin (Nat.le_add_right _ _)),
  fun _ => by simp [evalStackSteps, evalStackWithSteps]⟩⟩

/-- Matrix entry monotonicity translates to `linSum` and `polySum` inequalities. -/
theorem linSum_mono_add_polySum {n : Nat} {A B : DFMatrix n} (hle : dfMatLe A B)
    (j : Fin n) (s : StackState n) :
    linSum A j s ≤ linSum B j s + polySum B j s ∧ polySum A j s ≤ polySum B j s := by
  constructor
  · unfold linSum polySum
    rw [← sum_list_map_add]
    exact sum_finRange_map_le _ _ fun i => by
      have h := hle i j
      cases ha : A i j <;> cases hb : B i j <;> simp_all [DFWeight.le, DFWeight.toNat]
  · unfold polySum
    exact sum_finRange_map_le _ _ fun i => by
      have h := hle i j
      cases ha : A i j <;> cases hb : B i j <;> simp_all [DFWeight.le, DFWeight.toNat]

/-- Left monotonicity of `matJoin`. -/
theorem dfMatLe_join_left {n : Nat} (A B : DFMatrix n) : dfMatLe A (matJoin A B) :=
  fun i j => DFWeight.le_join_left (A i j) (B i j)

/-- Right monotonicity of `matJoin`. -/
theorem dfMatLe_join_right {n : Nat} (A B : DFMatrix n) : dfMatLe B (matJoin A B) :=
  fun i j => DFWeight.le_join_right (A i j) (B i j)

private theorem polyDF_ifTop {n : Nat} (r : Fin n) {pE p₀ p₁ : StackStmt n}
    (hE : PolyDFSpec pE) (h₀ : PolyDFSpec p₀) (h₁ : PolyDFSpec p₁) :
    PolyDFSpec (.ifTop r pE p₀ p₁) := by
  rcases hE with ⟨wE⟩; rcases h₀ with ⟨w₀⟩; rcases h₁ with ⟨w₁⟩
  let cO := max wE.cOut (max w₀.cOut w₁.cOut) + 1
  let dO := max wE.dOut (max w₀.dOut w₁.dOut)
  let kC := max wE.kConst (max w₀.kConst w₁.kConst)
  let cS := wE.cStep + w₀.cStep + w₁.cStep + 1
  let dS := max wE.dStep (max w₀.dStep w₁.dStep)
  refine ⟨⟨cO, dO, kC, cS, dS, fun s j => ?_, fun s => ?_⟩⟩
  · have liftBranch : ∀ {q : StackStmt n} (wq : PolyDFWitness q),
        dfMatLe (dfAnalyze q).mat (dfAnalyze (.ifTop r pE p₀ p₁)).mat →
        (∀ j, (dfAnalyze q).constPush j = true →
          (dfAnalyze (.ifTop r pE p₀ p₁)).constPush j = true) →
        wq.cOut + 1 ≤ cO → wq.dOut ≤ dO → wq.kConst ≤ kC →
        (evalStackStmt q s j).length ≤
          linSum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s +
          polySum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s *
            (cO * (polySum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s + 1) ^ dO) +
          (if (dfAnalyze (.ifTop r pE p₀ p₁)).constPush j then kC else 0) := by
      intro q wq hmat hcp hcO' hdO hkC
      have hq := wq.out_le s j
      obtain ⟨hL, hP⟩ := linSum_mono_add_polySum hmat j s
      set Pb := polySum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s
      have hpoly1 : polySum (dfAnalyze q).mat j s *
          (wq.cOut * (polySum (dfAnalyze q).mat j s + 1) ^ wq.dOut) ≤
          Pb * (wq.cOut * (Pb + 1) ^ dO) := by
        calc _ ≤ Pb * (wq.cOut * (Pb + 1) ^ wq.dOut) := poly_mono_eval hP
          _ ≤ Pb * (wq.cOut * (Pb + 1) ^ dO) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (Nat.succ_pos _) hdO))
      have hcomb : linSum (dfAnalyze q).mat j s +
          polySum (dfAnalyze q).mat j s * (wq.cOut * (polySum (dfAnalyze q).mat j s + 1) ^ wq.dOut) ≤
          linSum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s + Pb * (cO * (Pb + 1) ^ dO) := by
        have h1pow : 1 ≤ (Pb + 1) ^ dO := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hPb : Pb ≤ Pb * (Pb + 1) ^ dO := Nat.le_mul_of_pos_right Pb h1pow
        have hmul : Pb * ((wq.cOut + 1) * (Pb + 1) ^ dO) ≤ Pb * (cO * (Pb + 1) ^ dO) :=
          Nat.mul_le_mul_left Pb (Nat.mul_le_mul_right _ hcO')
        have hdist : Pb * (Pb + 1) ^ dO + Pb * (wq.cOut * (Pb + 1) ^ dO) =
            Pb * ((wq.cOut + 1) * (Pb + 1) ^ dO) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
        calc linSum (dfAnalyze q).mat j s +
              polySum (dfAnalyze q).mat j s * (wq.cOut * (polySum (dfAnalyze q).mat j s + 1) ^ wq.dOut)
            ≤ (linSum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s + Pb) + Pb * (wq.cOut * (Pb + 1) ^ dO) :=
              Nat.add_le_add hL hpoly1
          _ ≤ linSum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s +
              (Pb * (Pb + 1) ^ dO + Pb * (wq.cOut * (Pb + 1) ^ dO)) := by omega
          _ = linSum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s + Pb * ((wq.cOut + 1) * (Pb + 1) ^ dO) := by
              rw [hdist]
          _ ≤ linSum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s + Pb * (cO * (Pb + 1) ^ dO) :=
              Nat.add_le_add_left hmul _
      have hk_le : (if (dfAnalyze q).constPush j then wq.kConst else 0) ≤
          (if (dfAnalyze (.ifTop r pE p₀ p₁)).constPush j then kC else 0) := by
        by_cases hcq : (dfAnalyze q).constPush j = true
        · simp [hcq, hcp j hcq, hkC]
        · simp [hcq]
      omega
    have hmE : dfMatLe (dfAnalyze pE).mat (dfAnalyze (.ifTop r pE p₀ p₁)).mat :=
      dfMatLe_join_left _ _
    have hm₀ : dfMatLe (dfAnalyze p₀).mat (dfAnalyze (.ifTop r pE p₀ p₁)).mat :=
      dfMatLe_trans (dfMatLe_join_left _ _) (dfMatLe_join_right _ _)
    have hm₁ : dfMatLe (dfAnalyze p₁).mat (dfAnalyze (.ifTop r pE p₀ p₁)).mat :=
      dfMatLe_trans (dfMatLe_join_right _ _) (dfMatLe_join_right _ _)
    simp only [evalStackStmt]
    cases s r with
    | nil =>
        exact liftBranch wE hmE (fun _ h => by simp [dfAnalyze, h]) (by omega) (by omega) (by omega)
    | cons b _ =>
        cases b with
        | false =>
            exact liftBranch w₀ hm₀ (fun _ h => by simp [dfAnalyze, h]) (by omega) (by omega) (by omega)
        | true =>
            exact liftBranch w₁ hm₁ (fun _ h => by simp [dfAnalyze, h]) (by omega) (by omega) (by omega)
  · unfold evalStackSteps
    simp only [evalStackWithSteps]
    set T := totalStackLen s + 1
    have hT : 1 ≤ T := Nat.succ_pos _
    have hpow : 1 ≤ T ^ dS := Nat.one_le_pow _ _ hT
    have hsE : evalStackSteps pE s ≤ wE.cStep * T ^ dS :=
      Nat.le_trans (wE.step_le s) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (le_max_left _ _)))
    have hs₀ : evalStackSteps p₀ s ≤ w₀.cStep * T ^ dS :=
      Nat.le_trans (w₀.step_le s) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hT (Nat.le_trans (le_max_left _ _) (le_max_right _ _))))
    have hs₁ : evalStackSteps p₁ s ≤ w₁.cStep * T ^ dS :=
      Nat.le_trans (w₁.step_le s) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hT (Nat.le_trans (le_max_right _ _) (le_max_right _ _))))
    have hstep : ∀ {a : Nat}, (a ≤ wE.cStep * T ^ dS ∨ a ≤ w₀.cStep * T ^ dS ∨ a ≤ w₁.cStep * T ^ dS) →
        a + 1 ≤ cS * T ^ dS := by
      intro a ha
      have hmul : cS * T ^ dS = wE.cStep * T ^ dS + w₀.cStep * T ^ dS + w₁.cStep * T ^ dS + 1 * T ^ dS := by
        dsimp only [cS]; simp only [Nat.add_mul]
      omega
    cases s r with
    | nil => exact hstep (Or.inl hsE)
    | cons b _ =>
        cases b with
        | false => exact hstep (Or.inr (Or.inl hs₀))
        | true => exact hstep (Or.inr (Or.inr hs₁))

private theorem sumWeights_map_inf_of_mem {α : Type} (xs : List α) (f : α → DFWeight)
    {x : α} (hx : x ∈ xs) (hinf : f x = .inf) :
    sumWeights (xs.map f) = .inf := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.map_cons, sumWeights]
      rcases List.mem_cons.mp hx with rfl | hys
      · rw [hinf]; cases sumWeights (ys.map f) <;> rfl
      · rw [ih hys]; cases f y <;> rfl

private theorem sumWeights_map_inf_of_two_one {α : Type} (xs : List α) (hnd : xs.Nodup)
    (f : α → DFWeight) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y)
    (hfx : f x ≠ .zero) (hfy : f y ≠ .zero) :
    sumWeights (xs.map f) = .inf := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
      simp only [List.map_cons, sumWeights]
      have hnd_zs := (List.nodup_cons.mp hnd).2
      have hnot : z ∉ zs := (List.nodup_cons.mp hnd).1
      rcases List.mem_cons.mp hx with rfl | hxzs <;> rcases List.mem_cons.mp hy with hyz | hyzs
      · exact absurd hyz.symm hne
      · have hzs_nz : sumWeights (zs.map f) ≠ .zero := by
          intro hzero
          rw [sumWeights_eq_zero_iff] at hzero
          exact hfy (hzero (f y) (List.mem_map.mpr ⟨y, hyzs, rfl⟩))
        cases hfx' : f x <;> cases hsum : sumWeights (zs.map f) <;>
          simp_all [DFWeight.add]
      · subst hyz
        have hzs_nz : sumWeights (zs.map f) ≠ .zero := by
          intro hzero
          rw [sumWeights_eq_zero_iff] at hzero
          exact hfx (hzero (f x) (List.mem_map.mpr ⟨x, hxzs, rfl⟩))
        cases hfy' : f y <;> cases hsum : sumWeights (zs.map f) <;>
          simp_all [DFWeight.add]
      · rw [ih hnd_zs hxzs hyzs]
        cases f z <;> rfl

/-- Matrix product produces `.inf` when left factor is `.inf` and right is nonzero. -/
theorem matMul_eq_inf_of_inf_left {n : Nat} (A B : DFMatrix n) {i k j : Fin n}
    (ha : A i k = .inf) (hb : B k j ≠ .zero) :
    matMul A B i j = .inf := by
  apply sumWeights_map_inf_of_mem (List.finRange n) _ (List.mem_finRange k)
  rw [ha]
  cases hb' : B k j <;> simp [DFWeight.mul, hb'] at hb ⊢

/-- Matrix product produces `.inf` when left factor is nonzero and right is `.inf`. -/
theorem matMul_eq_inf_of_inf_right {n : Nat} (A B : DFMatrix n) {i k j : Fin n}
    (ha : A i k ≠ .zero) (hb : B k j = .inf) :
    matMul A B i j = .inf := by
  apply sumWeights_map_inf_of_mem (List.finRange n) _ (List.mem_finRange k)
  rw [hb]
  cases ha' : A i k <;> simp [DFWeight.mul, ha'] at ha ⊢

private theorem matMul_eq_inf_of_two_mid {n : Nat} (A B : DFMatrix n) {i j k₁ k₂ : Fin n}
    (hne : k₁ ≠ k₂) (h1 : A i k₁ ≠ .zero ∧ B k₁ j ≠ .zero) (h2 : A i k₂ ≠ .zero ∧ B k₂ j ≠ .zero) :
    matMul A B i j = .inf := by
  apply sumWeights_map_inf_of_two_one (List.finRange n) (List.nodup_finRange n)
    (fun k => DFWeight.mul (A i k) (B k j)) (List.mem_finRange k₁) (List.mem_finRange k₂) hne
  · cases ha : A i k₁ <;> cases hb : B k₁ j <;> simp_all [DFWeight.mul]
  · cases ha : A i k₂ <;> cases hb : B k₂ j <;> simp_all [DFWeight.mul]

private theorem poly_compose_mul {X P A d1 c2 d2 : Nat}
    (hX : X ≤ P * (A * (P + 1) ^ d1)) :
    X * (c2 * (X + 1) ^ d2) ≤
      P * (A * c2 * (A + 1) ^ d2 * (P + 1) ^ (d1 + (d1 + 1) * d2)) := by
  have h1p : 1 ≤ (P + 1) ^ (d1 + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hX1 : X + 1 ≤ (A + 1) * (P + 1) ^ (d1 + 1) := by
    have hP : P ≤ P + 1 := Nat.le_succ P
    have hmul : P * (A * (P + 1) ^ d1) ≤ A * (P + 1) ^ (d1 + 1) := by
      calc P * (A * (P + 1) ^ d1) ≤ (P + 1) * (A * (P + 1) ^ d1) := Nat.mul_le_mul_right _ hP
        _ = A * (P + 1) ^ (d1 + 1) := by rw [Nat.pow_succ]; ac_rfl
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpow : (X + 1) ^ d2 ≤ (A + 1) ^ d2 * (P + 1) ^ ((d1 + 1) * d2) := by
    calc (X + 1) ^ d2 ≤ ((A + 1) * (P + 1) ^ (d1 + 1)) ^ d2 := Nat.pow_le_pow_left hX1 d2
      _ = (A + 1) ^ d2 * ((P + 1) ^ (d1 + 1)) ^ d2 := Nat.mul_pow _ _ _
      _ = (A + 1) ^ d2 * (P + 1) ^ ((d1 + 1) * d2) := by rw [← Nat.pow_mul]
  calc X * (c2 * (X + 1) ^ d2)
      ≤ (P * (A * (P + 1) ^ d1)) * (c2 * ((A + 1) ^ d2 * (P + 1) ^ ((d1 + 1) * d2))) :=
          Nat.mul_le_mul hX (Nat.mul_le_mul_left c2 hpow)
    _ = P * (A * c2 * (A + 1) ^ d2 * ((P + 1) ^ d1 * (P + 1) ^ ((d1 + 1) * d2))) := by
          ac_rfl
    _ = P * (A * c2 * (A + 1) ^ d2 * (P + 1) ^ (d1 + (d1 + 1) * d2)) := by
          rw [← Nat.pow_add]

/-- Composition bound relating `.one`-weighted `linSum` to `matMul`. -/
theorem linSum_matMul_one_le {n : Nat} (M₁ M₂ : DFMatrix n) (j : Fin n) (s : StackState n) :
    ((List.finRange n).map fun m => if M₂ m j == .one then linSum M₁ m s else 0).sum ≤
      linSum (matMul M₁ M₂) j s + n * polySum (matMul M₁ M₂) j s := by
  have hrew : ((List.finRange n).map fun m => if M₂ m j == .one then linSum M₁ m s else 0).sum =
      ((List.finRange n).map fun i =>
        ((List.finRange n).map fun m =>
          if (M₂ m j == .one) && (M₁ i m == .one) then (s i).length else 0).sum).sum := by
    rw [sum_list_swap]
    congr 1
    exact List.map_congr_left fun m _ => by
      by_cases hm : (M₂ m j == .one) = true
      · simp only [hm, Bool.true_and]; rfl
      · simp [hm]
  rw [hrew]
  unfold linSum polySum
  rw [← sum_list_map_mul_const, ← sum_list_map_add]
  apply sum_finRange_map_le
  intro i
  have hcount_le : ∀ (p : Fin n → Bool),
      ((List.finRange n).map fun m => if p m then (s i).length else 0).sum =
        (List.finRange n).countP p * (s i).length := by
    intro p
    generalize List.finRange n = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases p x <;> simp [Nat.succ_mul, Nat.add_comm]
  rw [hcount_le]
  by_cases hzero : (List.finRange n).countP (fun m => (M₂ m j == .one) && (M₁ i m == .one)) = 0
  · simp [hzero]
  · by_cases hle1 : (List.finRange n).countP (fun m => (M₂ m j == .one) && (M₁ i m == .one)) ≤ 1
    · have heq1 : (List.finRange n).countP (fun m => (M₂ m j == .one) && (M₁ i m == .one)) = 1 := by omega
      rw [heq1, Nat.one_mul]
      have hex : ∃ m : Fin n, M₂ m j = .one ∧ M₁ i m = .one := by
        have hne0 : (List.finRange n).countP (fun m => (M₂ m j == .one) && (M₁ i m == .one)) ≠ 0 := by omega
        rw [ne_eq, List.countP_eq_zero] at hne0
        push Not at hne0
        rcases hne0 with ⟨m, _, hm⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact ⟨m, hm.1, hm.2⟩
      rcases hex with ⟨m, hm2, hm1⟩
      have hnz : matMul M₁ M₂ i j ≠ .zero :=
        (matMul_ne_zero_iff M₁ M₂ i j).mpr ⟨m, by simp [hm1], by simp [hm2]⟩
      cases hMij : matMul M₁ M₂ i j
      · exact absurd hMij hnz
      · simp
      · have hfls : (DFWeight.inf == DFWeight.one) = false := rfl
        simp only [hfls, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact Nat.le_mul_of_pos_left _ (Fin.pos i)
    · have htwo : ∃ m₁ m₂ : Fin n, m₁ ≠ m₂ ∧
          (M₂ m₁ j = .one ∧ M₁ i m₁ = .one) ∧ (M₂ m₂ j = .one ∧ M₁ i m₂ = .one) := by
        by_contra hnot
        have huniq : ∀ a ∈ List.finRange n, ∀ b ∈ List.finRange n,
            ((M₂ a j == .one) && (M₁ i a == .one)) = true →
            ((M₂ b j == .one) && (M₁ i b == .one)) = true → a = b := by
          intro a _ b _ ha hb
          by_contra hne
          simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
          exact hnot ⟨a, b, hne, ha, hb⟩
        have := list_countP_le_one_of_nodup (List.finRange n) (List.nodup_finRange n) _ huniq
        omega
      rcases htwo with ⟨m₁, m₂, hne, ⟨hm21, hm11⟩, ⟨hm22, hm12⟩⟩
      have hinf : matMul M₁ M₂ i j = .inf :=
        matMul_eq_inf_of_two_mid M₁ M₂ hne ⟨by simp [hm11], by simp [hm21]⟩ ⟨by simp [hm12], by simp [hm22]⟩
      have hcnt_le_n : (List.finRange n).countP (fun m => (M₂ m j == .one) && (M₁ i m == .one)) ≤ n := by
        simpa [List.length_finRange] using
          List.countP_le_length (l := List.finRange n) (p := fun m => (M₂ m j == .one) && (M₁ i m == .one))
      simp only [hinf, beq_self_eq_true, ↓reduceIte]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hcnt_le_n) (by omega)

private theorem polyDF_seq {n : Nat} {p₁ p₂ : StackStmt n}
    (h₁ : PolyDFSpec p₁) (h₂ : PolyDFSpec p₂) :
    PolyDFSpec (.seq p₁ p₂) := by
  rcases h₁ with ⟨w₁⟩; rcases h₂ with ⟨w₂⟩
  let M₁ := (dfAnalyze p₁).mat
  let M₂ := (dfAnalyze p₂).mat
  let C₁ := (dfAnalyze p₁).constPush
  let C₂ := (dfAnalyze p₂).constPush
  let M := matMul M₁ M₂
  let C := (dfAnalyze (.seq p₁ p₂)).constPush
  let A_poly := n * (1 + w₁.cOut + w₁.kConst) + 1
  let c_poly := n + n * w₁.cOut + A_poly * w₂.cOut * (A_poly + 1) ^ w₂.dOut
  let d_poly := max w₁.dOut (w₁.dOut + (w₁.dOut + 1) * w₂.dOut)
  let k_const := w₂.kConst + n * w₁.kConst + (n * w₁.kConst) * (w₂.cOut * (n * w₁.kConst + 1) ^ w₂.dOut)
  obtain ⟨cL1, dL1, hLen1⟩ := polyDFWitness_totalStackLen_le w₁
  let cS := w₁.cStep + w₂.cStep * (cL1 + 1) ^ w₂.dStep
  let dS := max w₁.dStep (dL1 * w₂.dStep)
  refine ⟨⟨c_poly, d_poly, k_const, cS, dS, fun s j => ?_, fun s => ?_⟩⟩
  · let s₁ := evalStackStmt p₁ s
    have h2 := w₂.out_le s₁ j
    have hC₁_to_C : ∀ m : Fin n, C₁ m = true → M₂ m j ≠ .zero → C j = true := by
      intro m hm hmat
      simp only [C, dfAnalyze, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        bne_iff_ne, ne_eq, List.mem_finRange, true_and]
      exact Or.inr ⟨m, hm, hmat⟩
    have hC₂_to_C : C₂ j = true → C j = true := by
      intro h; simp [C, dfAnalyze, C₂, h]
    -- Bound `linSum M₂ j s₁`
    have hlin_bound : linSum M₂ j s₁ ≤
        linSum M j s + n * polySum M j s +
        n * (polySum M j s * (w₁.cOut * (polySum M j s + 1) ^ w₁.dOut)) +
        (if C j then n * w₁.kConst else 0) := by
      unfold linSum
      have h1 : ((List.finRange n).map fun m => if M₂ m j == .one then (s₁ m).length else 0).sum ≤
          ((List.finRange n).map fun m =>
            (if M₂ m j == .one then linSum M₁ m s else 0) +
            (if M₂ m j == .one then polySum M₁ m s * (w₁.cOut * (polySum M₁ m s + 1) ^ w₁.dOut) else 0) +
            (if M₂ m j == .one then (if C₁ m then w₁.kConst else 0) else 0)).sum := by
        apply sum_finRange_map_le
        intro m
        by_cases hm : (M₂ m j == .one) = true
        · simp only [hm, ↓reduceIte]
          exact w₁.out_le s m
        · simp [hm]
      rw [sum_list_map_add, sum_list_map_add] at h1
      have hA : ((List.finRange n).map fun m => if M₂ m j == .one then linSum M₁ m s else 0).sum ≤
          linSum M j s + n * polySum M j s := linSum_matMul_one_le M₁ M₂ j s
      -- Part B: sum of polySum M₁ m s * ... over M₂ m j == .one
      have hB : ((List.finRange n).map fun m =>
            if M₂ m j == .one then polySum M₁ m s * (w₁.cOut * (polySum M₁ m s + 1) ^ w₁.dOut) else 0).sum ≤
          n * (polySum M j s * (w₁.cOut * (polySum M j s + 1) ^ w₁.dOut)) := by
        have hle_m : ∀ m : Fin n,
            (if M₂ m j == .one then polySum M₁ m s * (w₁.cOut * (polySum M₁ m s + 1) ^ w₁.dOut) else 0) ≤
            polySum M j s * (w₁.cOut * (polySum M j s + 1) ^ w₁.dOut) := by
          intro m
          by_cases hm : (M₂ m j == .one) = true
          · simp only [hm, ↓reduceIte]
            apply poly_mono_eval
            unfold polySum
            apply sum_finRange_map_le
            intro i
            by_cases hi : M₁ i m = .inf
            · have hm_eq : M₂ m j = .one := beq_iff_eq.mp hm
              have hinf : M i j = .inf := matMul_eq_inf_of_inf_left M₁ M₂ hi (by simp [hm_eq])
              simp [hi, hinf]
            · simp [hi]
          · simp [hm]
        calc _ ≤ ((List.finRange n).map fun _ =>
                polySum M j s * (w₁.cOut * (polySum M j s + 1) ^ w₁.dOut)).sum :=
              sum_finRange_map_le _ _ hle_m
          _ = n * (polySum M j s * (w₁.cOut * (polySum M j s + 1) ^ w₁.dOut)) := by
              rw [sum_list_const_eq, List.length_finRange]
      -- Part C: sum of constPush
      have hC : ((List.finRange n).map fun m =>
            if M₂ m j == .one then (if C₁ m then w₁.kConst else 0) else 0).sum ≤
          (if C j then n * w₁.kConst else 0) := by
        by_cases hcj : C j = true
        · simp only [hcj, ↓reduceIte]
          calc _ ≤ ((List.finRange n).map fun m => if M₂ m j == .one then w₁.kConst else 0).sum :=
                sum_finRange_map_le _ _ fun m => by
                  by_cases hm : (M₂ m j == .one) = true
                  · simp only [hm, ↓reduceIte]
                    by_cases hc : C₁ m = true
                    · simp [hc]
                    · simp [hc]
                  · simp [hm]
            _ ≤ n * w₁.kConst := sum_finRange_const_le w₁.kConst (fun m => M₂ m j == .one)
        · have hzero : ((List.finRange n).map fun m =>
              if M₂ m j == .one then (if C₁ m then w₁.kConst else 0) else 0).sum = 0 := by
            have hall : ∀ m : Fin n,
                (if M₂ m j == .one then (if C₁ m then w₁.kConst else 0) else 0) = 0 := by
              intro m
              by_cases hm : (M₂ m j == .one) = true
              · have hm_eq : M₂ m j = .one := beq_iff_eq.mp hm
                have hcm : C₁ m = false := by
                  by_contra hct
                  exact absurd (hC₁_to_C m (Bool.eq_true_of_not_eq_false hct) (by simp [hm_eq])) hcj
                simp [hm, hcm]
              · simp [hm]
            calc _ = ((List.finRange n).map fun _ => 0).sum := by
                    congr 1; exact List.map_congr_left fun m _ => hall m
              _ = 0 := by rw [sum_list_const_eq, Nat.mul_zero]
          simpa [hcj] using hzero
      exact Nat.le_trans h1 (Nat.add_le_add (Nat.add_le_add hA hB) hC)
    -- Bound `polySum M₂ j s₁`
    have hpoly_s1 : polySum M₂ j s₁ ≤
        polySum M j s * ((n * (1 + w₁.cOut + w₁.kConst) + 1) * (polySum M j s + 1) ^ w₁.dOut) +
        (if polySum M j s == 0 then (if C j then n * w₁.kConst else 0) else 0) := by
      have hm_le : ∀ m : Fin n, (if M₂ m j == .inf then (s₁ m).length else 0) ≤
          polySum M j s * (1 + w₁.cOut * (polySum M j s + 1) ^ w₁.dOut) +
            (if C j then w₁.kConst else 0) := by
        intro m
        by_cases hm : (M₂ m j == .inf) = true
        · have hm_eq : M₂ m j = .inf := beq_iff_eq.mp hm
          simp only [hm, ↓reduceIte]
          have hm_out := w₁.out_le s m
          have hLP : linSum M₁ m s + polySum M₁ m s ≤ polySum M j s := by
            unfold linSum polySum
            rw [← sum_list_map_add]
            apply sum_finRange_map_le
            intro i
            by_cases hnz : M₁ i m = .zero
            · simp [hnz]
            · have hinf : M i j = .inf := matMul_eq_inf_of_inf_right M₁ M₂ hnz hm_eq
              cases hi : M₁ i m <;> simp [hinf]
          have hL_le : linSum M₁ m s ≤ polySum M j s := Nat.le_trans (Nat.le_add_right _ _) hLP
          have hP_le : polySum M₁ m s ≤ polySum M j s := Nat.le_trans (Nat.le_add_left _ _) hLP
          have hpoly_m : polySum M₁ m s * (w₁.cOut * (polySum M₁ m s + 1) ^ w₁.dOut) ≤
              polySum M j s * (w₁.cOut * (polySum M j s + 1) ^ w₁.dOut) := poly_mono_eval hP_le
          have hc_m : (if C₁ m then w₁.kConst else 0) ≤ (if C j then w₁.kConst else 0) := by
            by_cases hc1 : C₁ m = true
            · simp [hc1, hC₁_to_C m hc1 (by simp [hm_eq])]
            · simp [hc1]
          rw [Nat.mul_add, Nat.mul_one]
          have htot := Nat.add_le_add (Nat.add_le_add hL_le hpoly_m) hc_m
          exact Nat.le_trans hm_out htot
        · simp [hm]
      have hsum_m : polySum M₂ j s₁ ≤
          n * (polySum M j s * (1 + w₁.cOut * (polySum M j s + 1) ^ w₁.dOut)) +
          n * (if C j then w₁.kConst else 0) := by
        unfold polySum
        have := sum_finRange_map_le _ _ hm_le
        rw [sum_list_map_add, sum_list_const_eq, sum_list_const_eq, List.length_finRange] at this
        exact this
      by_cases hP0 : polySum M j s = 0
      · simp only [hP0, Nat.zero_mul, beq_self_eq_true, ↓reduceIte] at hsum_m ⊢
        by_cases hcj : C j = true
        · simp [hcj] at hsum_m ⊢; exact hsum_m
        · simp [hcj] at hsum_m ⊢; exact hsum_m
      · have hP_pos : 1 ≤ polySum M j s := Nat.pos_of_ne_zero hP0
        have h1pow : 1 ≤ (polySum M j s + 1) ^ w₁.dOut := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hk_le : n * (if C j then w₁.kConst else 0) ≤
            polySum M j s * (n * w₁.kConst * (polySum M j s + 1) ^ w₁.dOut) := by
          have h1 : n * (if C j then w₁.kConst else 0) ≤ n * w₁.kConst := by
            by_cases hcj : C j = true <;> simp [hcj]
          calc n * (if C j then w₁.kConst else 0) ≤ 1 * (n * w₁.kConst * 1) := by simpa using h1
            _ ≤ polySum M j s * (n * w₁.kConst * (polySum M j s + 1) ^ w₁.dOut) :=
                Nat.mul_le_mul hP_pos (Nat.mul_le_mul_left _ h1pow)
        have hmain : n * (polySum M j s * (1 + w₁.cOut * (polySum M j s + 1) ^ w₁.dOut)) ≤
            polySum M j s * ((n + n * w₁.cOut) * (polySum M j s + 1) ^ w₁.dOut) := by
          have h1 : n * (polySum M j s * 1) ≤ polySum M j s * (n * (polySum M j s + 1) ^ w₁.dOut) := by
            rw [Nat.mul_one, Nat.mul_comm n (polySum M j s)]
            exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right n h1pow)
          have h2 : n * (polySum M j s * (w₁.cOut * (polySum M j s + 1) ^ w₁.dOut)) =
              polySum M j s * ((n * w₁.cOut) * (polySum M j s + 1) ^ w₁.dOut) := by ac_rfl
          rw [Nat.mul_add (polySum M j s), Nat.mul_add n, Nat.add_mul n (n * w₁.cOut),
            Nat.mul_add (polySum M j s)]
          exact Nat.add_le_add h1 (le_of_eq h2)
        have hfin : n * (polySum M j s * (1 + w₁.cOut * (polySum M j s + 1) ^ w₁.dOut)) +
            n * (if C j then w₁.kConst else 0) ≤
            polySum M j s * ((n * (1 + w₁.cOut + w₁.kConst) + 1) * (polySum M j s + 1) ^ w₁.dOut) := by
          have hmul : (n + n * w₁.cOut + n * w₁.kConst) ≤ n * (1 + w₁.cOut + w₁.kConst) + 1 := by
            simp only [Nat.mul_add, Nat.mul_one]; omega
          calc _ ≤ polySum M j s * ((n + n * w₁.cOut) * (polySum M j s + 1) ^ w₁.dOut) +
                polySum M j s * (n * w₁.kConst * (polySum M j s + 1) ^ w₁.dOut) :=
                Nat.add_le_add hmain hk_le
            _ = polySum M j s * ((n + n * w₁.cOut + n * w₁.kConst) * (polySum M j s + 1) ^ w₁.dOut) := by
                rw [← Nat.mul_add (polySum M j s), ← Nat.add_mul]
            _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmul)
        have hbne : (polySum M j s == 0) = false := beq_false_of_ne hP0
        simp only [hbne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.le_trans hsum_m hfin
    -- Combine `hlin_bound` and `hpoly_s1`
    set P := polySum M j s
    have hpoly_term : polySum M₂ j s₁ * (w₂.cOut * (polySum M₂ j s₁ + 1) ^ w₂.dOut) ≤
        P * (A_poly * w₂.cOut * (A_poly + 1) ^ w₂.dOut *
          (P + 1) ^ (w₁.dOut + (w₁.dOut + 1) * w₂.dOut)) +
        (if C j then (n * w₁.kConst) * (w₂.cOut * (n * w₁.kConst + 1) ^ w₂.dOut) else 0) := by
      by_cases hP0 : P = 0
      · have hs1_le : polySum M₂ j s₁ ≤ (if C j then n * w₁.kConst else 0) := by
          simpa [P, hP0] using hpoly_s1
        by_cases hcj : C j = true
        · simp only [hcj, ↓reduceIte] at hs1_le ⊢
          exact Nat.le_trans (poly_mono_eval hs1_le) (Nat.le_add_left _ _)
        · have hs1_0 : polySum M₂ j s₁ = 0 := by
            simp only [hcj, Bool.false_eq_true, ↓reduceIte] at hs1_le
            omega
          simp [hs1_0, hcj]
      · have hbne : (P == 0) = false := beq_false_of_ne hP0
        have hs1_le : polySum M₂ j s₁ ≤ P * (A_poly * (P + 1) ^ w₁.dOut) := by
          simpa [P, hbne, A_poly] using hpoly_s1
        exact Nat.le_trans (poly_compose_mul hs1_le) (Nat.le_add_right _ _)
    have hcomb1 : n * P + n * (P * (w₁.cOut * (P + 1) ^ w₁.dOut)) +
        P * (A_poly * w₂.cOut * (A_poly + 1) ^ w₂.dOut *
          (P + 1) ^ (w₁.dOut + (w₁.dOut + 1) * w₂.dOut)) ≤
        P * (c_poly * (P + 1) ^ d_poly) := by
      have h1pow : 1 ≤ (P + 1) ^ d_poly := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hd1 : (P + 1) ^ w₁.dOut ≤ (P + 1) ^ d_poly :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have hd2 : (P + 1) ^ (w₁.dOut + (w₁.dOut + 1) * w₂.dOut) ≤ (P + 1) ^ d_poly :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have ha1 : n * P ≤ P * (n * (P + 1) ^ d_poly) := by
        rw [Nat.mul_comm n P]; exact Nat.mul_le_mul_left P (Nat.le_mul_of_pos_right n h1pow)
      have ha2 : n * (P * (w₁.cOut * (P + 1) ^ w₁.dOut)) ≤
          P * (n * w₁.cOut * (P + 1) ^ d_poly) := by
        calc n * (P * (w₁.cOut * (P + 1) ^ w₁.dOut)) = P * (n * w₁.cOut * (P + 1) ^ w₁.dOut) := by ac_rfl
          _ ≤ P * (n * w₁.cOut * (P + 1) ^ d_poly) :=
              Nat.mul_le_mul_left P (Nat.mul_le_mul_left _ hd1)
      have ha3 : P * (A_poly * w₂.cOut * (A_poly + 1) ^ w₂.dOut *
            (P + 1) ^ (w₁.dOut + (w₁.dOut + 1) * w₂.dOut)) ≤
          P * (A_poly * w₂.cOut * (A_poly + 1) ^ w₂.dOut * (P + 1) ^ d_poly) :=
        Nat.mul_le_mul_left P (Nat.mul_le_mul_left _ hd2)
      calc n * P + n * (P * (w₁.cOut * (P + 1) ^ w₁.dOut)) +
            P * (A_poly * w₂.cOut * (A_poly + 1) ^ w₂.dOut *
              (P + 1) ^ (w₁.dOut + (w₁.dOut + 1) * w₂.dOut))
          ≤ P * (n * (P + 1) ^ d_poly) + P * (n * w₁.cOut * (P + 1) ^ d_poly) +
              P * (A_poly * w₂.cOut * (A_poly + 1) ^ w₂.dOut * (P + 1) ^ d_poly) :=
            Nat.add_le_add (Nat.add_le_add ha1 ha2) ha3
        _ = P * (c_poly * (P + 1) ^ d_poly) := by
            dsimp only [c_poly]
            rw [← Nat.mul_add P, ← Nat.mul_add P, ← Nat.add_mul, ← Nat.add_mul]
    have hk_tot : (if C j then n * w₁.kConst else 0) +
        (if C j then (n * w₁.kConst) * (w₂.cOut * (n * w₁.kConst + 1) ^ w₂.dOut) else 0) +
        (if C₂ j then w₂.kConst else 0) ≤
        (if C j then k_const else 0) := by
      by_cases hc2 : C₂ j = true
      · have hcj : C j = true := hC₂_to_C hc2
        simp only [hcj, hc2, ↓reduceIte, k_const]
        omega
      · by_cases hcj : C j = true
        · simp only [hcj, hc2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, k_const]
          omega
        · simp [hcj, hc2]
    have h2' : (evalStackStmt p₂ s₁ j).length ≤
        linSum M₂ j s₁ + polySum M₂ j s₁ * (w₂.cOut * (polySum M₂ j s₁ + 1) ^ w₂.dOut) +
          (if C₂ j then w₂.kConst else 0) := by
      simpa [M₂, C₂] using h2
    have hsum_out : linSum M₂ j s₁ + polySum M₂ j s₁ * (w₂.cOut * (polySum M₂ j s₁ + 1) ^ w₂.dOut) +
          (if C₂ j then w₂.kConst else 0) ≤
        linSum M j s + P * (c_poly * (P + 1) ^ d_poly) + (if C j then k_const else 0) := by
      have := Nat.add_le_add (Nat.add_le_add hlin_bound hpoly_term) (le_rfl (a := if C₂ j then w₂.kConst else 0))
      have hstep1 : linSum M j s + n * P + n * (P * (w₁.cOut * (P + 1) ^ w₁.dOut)) +
            (if C j then n * w₁.kConst else 0) +
            (P * (A_poly * w₂.cOut * (A_poly + 1) ^ w₂.dOut *
              (P + 1) ^ (w₁.dOut + (w₁.dOut + 1) * w₂.dOut)) +
            (if C j then (n * w₁.kConst) * (w₂.cOut * (n * w₁.kConst + 1) ^ w₂.dOut) else 0)) +
            (if C₂ j then w₂.kConst else 0) ≤
          linSum M j s + P * (c_poly * (P + 1) ^ d_poly) + (if C j then k_const else 0) := by
        dsimp only [P] at hcomb1 ⊢
        omega
      exact Nat.le_trans this hstep1
    simpa [evalStackStmt, s₁, M, C, dfAnalyze] using Nat.le_trans h2' hsum_out
  · rw [evalStackSteps_seq]
    set T := totalStackLen s + 1
    have hT : 1 ≤ T := Nat.succ_pos _
    have hs1 : evalStackSteps p₁ s ≤ w₁.cStep * T ^ dS :=
      Nat.le_trans (w₁.step_le s) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (le_max_left _ _)))
    have hlen1 : totalStackLen (evalStackStmt p₁ s) + 1 ≤ (cL1 + 1) * T ^ dL1 := by
      have h1 : 1 ≤ T ^ dL1 := Nat.one_le_pow _ _ hT
      have hLs : totalStackLen (evalStackStmt p₁ s) ≤ cL1 * T ^ dL1 := hLen1 s
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hs2 : evalStackSteps p₂ (evalStackStmt p₁ s) ≤
        w₂.cStep * (cL1 + 1) ^ w₂.dStep * T ^ dS := by
      have hpow : (totalStackLen (evalStackStmt p₁ s) + 1) ^ w₂.dStep ≤
          (cL1 + 1) ^ w₂.dStep * T ^ (dL1 * w₂.dStep) := by
        calc (totalStackLen (evalStackStmt p₁ s) + 1) ^ w₂.dStep
            ≤ ((cL1 + 1) * T ^ dL1) ^ w₂.dStep := Nat.pow_le_pow_left hlen1 _
          _ = (cL1 + 1) ^ w₂.dStep * (T ^ dL1) ^ w₂.dStep := Nat.mul_pow _ _ _
          _ = (cL1 + 1) ^ w₂.dStep * T ^ (dL1 * w₂.dStep) := by rw [← Nat.pow_mul]
      calc evalStackSteps p₂ (evalStackStmt p₁ s)
          ≤ w₂.cStep * (totalStackLen (evalStackStmt p₁ s) + 1) ^ w₂.dStep := w₂.step_le _
        _ ≤ w₂.cStep * ((cL1 + 1) ^ w₂.dStep * T ^ (dL1 * w₂.dStep)) :=
            Nat.mul_le_mul_left _ hpow
        _ = w₂.cStep * (cL1 + 1) ^ w₂.dStep * T ^ (dL1 * w₂.dStep) := by rw [Nat.mul_assoc]
        _ ≤ w₂.cStep * (cL1 + 1) ^ w₂.dStep * T ^ dS :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (le_max_right _ _))
    dsimp only [cS]
    rw [Nat.add_mul]
    omega

/-! ### Loop Case of `PolyDFWitness` via Topological SCC Rank Induction -/

/-- Number of registers `u` with `(u == j) || reachMat M u j`, serving as a topological SCC rank. -/
def reachEqCount {n : Nat} (M : DFMatrix n) (j : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => (u == j) || reachMat M u j)).length

/-- `reachEqCount` is at least `1` by reflexivity. -/
theorem reachEqCount_pos {n : Nat} (M : DFMatrix n) (j : Fin n) :
    1 ≤ reachEqCount M j := by
  unfold reachEqCount
  have hmem : j ∈ (List.finRange n).filter (fun u => (u == j) || reachMat M u j) := by
    simp [List.mem_filter, List.mem_finRange]
  exact List.length_pos_of_mem hmem

/-- `reachEqCount` is at most `n`. -/
theorem reachEqCount_le_n {n : Nat} (M : DFMatrix n) (j : Fin n) :
    reachEqCount M j ≤ n := by
  unfold reachEqCount
  simpa [List.length_finRange] using
    List.length_filter_le (fun u => (u == j) || reachMat M u j) (List.finRange n)

private theorem filter_nodup_length_lt_of_subset {α : Type} [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) (p q : α → Bool)
    (hsub : ∀ x ∈ xs, p x = true → q x = true)
    {w : α} (hw : w ∈ xs) (hpw : p w = false) (hqw : q w = true) :
    (xs.filter p).length < (xs.filter q).length := by
  induction xs with
  | nil => cases hw
  | cons x xs ih =>
      have hnd_xs := (List.nodup_cons.mp hnd).2
      have hsub_xs : ∀ y ∈ xs, p y = true → q y = true := fun y hy =>
        hsub y (List.mem_cons_of_mem x hy)
      rcases List.mem_cons.mp hw with rfl | hw_xs
      · have hle : (xs.filter p).length ≤ (xs.filter q).length := by
          clear * - hsub_xs
          induction xs with
          | nil => simp
          | cons a as iha =>
              have iha' := iha fun y hy => hsub_xs y (List.mem_cons_of_mem a hy)
              by_cases hpa : p a = true
              · have hqa := hsub_xs a List.mem_cons_self hpa
                simp [hpa, hqa]
                omega
              · by_cases hqa : q a = true <;> simp [hpa, hqa] <;> omega
        simp [hpw, hqw]
        omega
      · have hlt := ih hnd_xs hsub_xs hw_xs
        by_cases hpx : p x = true
        · have hqx := hsub x List.mem_cons_self hpx
          simp [hpx, hqx]
          exact hlt
        · by_cases hqx : q x = true <;> simp [hpx, hqx] <;> omega

/-- Strict drop in `reachEqCount` across strict reachability. -/
theorem reachEqCount_lt_of_strict {n : Nat} (M : DFMatrix n) {u j : Fin n}
    (huj : reachMat M u j = true) (hju : reachMat M j u = false) :
    reachEqCount M u < reachEqCount M j := by
  unfold reachEqCount
  apply filter_nodup_length_lt_of_subset (List.finRange n) (List.nodup_finRange n)
    (fun w => (w == u) || reachMat M w u) (fun w => (w == j) || reachMat M w j)
  · intro w _ hw
    simp only [Bool.or_eq_true, beq_iff_eq] at hw ⊢
    rcases hw with rfl | hwu
    · exact Or.inr huj
    · exact Or.inr (reachMat_trans hwu huj)
  · exact List.mem_finRange j
  · have hne : j ≠ u := by
      intro heq; subst heq; rw [huj] at hju; cases hju
    simp [hne, hju]
  · simp

private theorem hasDep_mono_strict {n : Nat} (B : DFMatrix n) (C : Fin n → Bool) {u j : Fin n}
    (huj : reachMat B u j = true) (hju : reachMat B j u = false)
    (hdep : hasDepOnEarlierOrConst B C u = true) :
    hasDepOnEarlierOrConst B C j = true := by
  unfold hasDepOnEarlierOrConst cReach at hdep ⊢
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    List.mem_finRange, true_and] at hdep ⊢
  rcases hdep with (hcu | ⟨m, hcm, hmu⟩) | ⟨w, hwne, hwu⟩
  · exact Or.inl (Or.inr ⟨u, hcu, huj⟩)
  · exact Or.inl (Or.inr ⟨m, hcm, reachMat_trans hmu huj⟩)
  · have hwj : w ≠ j := by
      intro heq; subst heq; rw [hwu] at hju; cases hju
    exact Or.inr ⟨w, hwj, reachMat_trans hwu huj⟩

private theorem sccHasDep_mono_strict {n : Nat} (B : DFMatrix n) (C : Fin n → Bool) {u j : Fin n}
    (huj : reachMat B u j = true) (hju : reachMat B j u = false)
    (hscc : sccHasDep B C u = true) :
    hasDepOnEarlierOrConst B C j = true := by
  unfold sccHasDep at hscc
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_finRange,
    true_and] at hscc
  rcases hscc with hd | ⟨u', ⟨hu'u, huu'⟩, hd⟩
  · exact hasDep_mono_strict B C huj hju hd
  · have hu'j : reachMat B u' j = true := reachMat_trans hu'u huj
    have hju' : reachMat B j u' = false := by
      by_contra ht
      have ht' := Bool.eq_true_of_not_eq_false ht
      have hbad := reachMat_trans ht' hu'u
      rw [hbad] at hju; cases hju
    exact hasDep_mono_strict B C hu'j hju' hd

/-- Strictly earlier dependencies lift cleanly through `loopDFAnalysis`. -/
theorem loopDFAnalysis_strict_lift {n : Nat} (r : Fin n) (df : DFAnalysis n)
    (hbc : hasBranchingCycle df.mat = false) {u j : Fin n}
    (huj : reachMat df.mat u j = true) (hju : reachMat df.mat j u = false)
    {w : Fin n} (hw : (loopDFAnalysis r df).mat w u ≠ .zero) :
    (loopDFAnalysis r df).mat w j = .inf := by
  let B := df.mat
  let C := df.constPush
  have hbcB : hasBranchingCycle B = false := hbc
  have hw_cases : w = u ∨ reachMat B w u = true ∨ (w = r ∧ sccHasDep B C u = true) := by
    dsimp only [loopDFAnalysis, B, C] at hw
    change (if hasBranchingCycle (df.mat) then _ else _) ≠ DFWeight.zero at hw
    dsimp only [B, C] at hbcB
    simp only [hbcB, Bool.false_eq_true, ↓reduceIte] at hw
    by_cases hsu : isSingletonSCC B u = true
    · have hsu' : isSingletonSCC df.mat u = true := hsu
      simp only [hsu', ↓reduceIte] at hw
      by_cases hwu : w = u
      · exact Or.inl hwu
      · have hne : (w == u) = false := beq_false_of_ne hwu
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hw
        by_cases hdep : (reachMat df.mat w u || ((w == r) && hasDepOnEarlierOrConst df.mat df.constPush u)) = true
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdep
          rcases hdep with hwu' | ⟨rfl, hd⟩
          · exact Or.inr (Or.inl hwu')
          · exact Or.inr (Or.inr ⟨rfl, by simp [sccHasDep, B, C, hd]⟩)
        · simp [hdep] at hw
    · have hsu' : isSingletonSCC df.mat u = false := Bool.eq_false_iff.mpr hsu
      simp only [hsu', Bool.false_eq_true, ↓reduceIte] at hw
      by_cases hc : ((w == u) || reachMat df.mat w u || ((w == r) && sccHasDep df.mat df.constPush u)) = true
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with (rfl | hwu') | ⟨rfl, hs⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hwu')
        · exact Or.inr (Or.inr ⟨rfl, hs⟩)
      · simp [hc] at hw
  have hw_j : (w ≠ j ∧ reachMat B w j = true) ∨ (w = r ∧ hasDepOnEarlierOrConst B C j = true) := by
    rcases hw_cases with rfl | hwu | ⟨rfl, hs⟩
    · left
      refine ⟨?_, huj⟩
      intro heq; subst heq; rw [huj] at hju; cases hju
    · left
      refine ⟨?_, reachMat_trans hwu huj⟩
      intro heq; subst heq; rw [hwu] at hju; cases hju
    · right
      exact ⟨rfl, sccHasDep_mono_strict B C huj hju hs⟩
  dsimp only [loopDFAnalysis, B, C] at hbcB ⊢
  simp only [hbcB, Bool.false_eq_true, ↓reduceIte]
  by_cases hsj : isSingletonSCC B j = true
  · have hsj' : isSingletonSCC df.mat j = true := hsj
    simp only [hsj', ↓reduceIte]
    rcases hw_j with ⟨hwj, hwj_r⟩ | ⟨rfl, hdep_j⟩
    · have hne : (w == j) = false := beq_false_of_ne hwj
      dsimp only [B] at hwj_r
      simp [hne, hwj_r]
    · dsimp only [B, C] at hdep_j
      by_cases hwj : w = j
      · subst hwj; simp [hdep_j]
      · have hne : (w == j) = false := beq_false_of_ne hwj
        simp [hne, hdep_j]
  · have hsj' : isSingletonSCC df.mat j = false := Bool.eq_false_iff.mpr hsj
    simp only [hsj', Bool.false_eq_true, ↓reduceIte]
    rcases hw_j with ⟨_, hwj_r⟩ | ⟨rfl, hdep_j⟩
    · dsimp only [B] at hwj_r
      simp [hwj_r]
    · dsimp only [B, C] at hdep_j
      simp [sccHasDep, hdep_j]

/-- Summing linear dependencies over an SCC exchanges cleanly into matrix weights. -/
theorem polyDF_loop_scc_sum_exchange {n : Nat} (B : DFMatrix n)
    (hbc : hasBranchingCycle B = false) (j : Fin n) (s : StackState n) :
    let inSCC : Fin n → Bool := fun m => (m == j) || (reachMat B m j && reachMat B j m)
    ((List.finRange n).map fun m =>
      if inSCC m then ((List.finRange n).map fun i =>
        if inSCC i && (B i m == .one) then (s i).length else 0).sum else 0).sum ≤
    ((List.finRange n).map fun i => if inSCC i then (s i).length else 0).sum := by
  intro inSCC
  have hswap : ((List.finRange n).map fun m =>
      if inSCC m then ((List.finRange n).map fun i =>
        if inSCC i && (B i m == .one) then (s i).length else 0).sum else 0).sum =
      ((List.finRange n).map fun i =>
        ((List.finRange n).map fun m =>
          if inSCC m && inSCC i && (B i m == .one) then (s i).length else 0).sum).sum := by
    rw [sum_list_swap]
    congr 1
    exact List.map_congr_left fun m _ => by
      by_cases hm : inSCC m = true
      · simp only [hm, Bool.true_and, ↓reduceIte]
      · simp [hm]
  rw [hswap]
  apply sum_finRange_map_le
  intro i
  by_cases hi : inSCC i = true
  · simp only [hi, ↓reduceIte]
    have hcount_le : ∀ p : Fin n → Bool,
        ((List.finRange n).map fun m => if p m then (s i).length else 0).sum =
          (List.finRange n).countP p * (s i).length := by
      intro p
      generalize List.finRange n = xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
          cases p x <;> simp [Nat.succ_mul, Nat.add_comm]
    have hrew : ((List.finRange n).map fun m =>
        if inSCC m && true && (B i m == .one) then (s i).length else 0).sum =
        (List.finRange n).countP (fun m => inSCC m && (B i m == .one)) * (s i).length := by
      rw [← hcount_le]
      congr 1
      exact List.map_congr_left fun m _ => by simp
    rw [hrew]
    have huniq : ∀ m₁ ∈ List.finRange n, ∀ m₂ ∈ List.finRange n,
        (inSCC m₁ && (B i m₁ == .one)) = true →
        (inSCC m₂ && (B i m₂ == .one)) = true → m₁ = m₂ := by
      intro m₁ _ m₂ _ hm₁ hm₂
      simp only [Bool.and_eq_true, beq_iff_eq] at hm₁ hm₂
      rcases hm₁ with ⟨hsm1, hb1⟩
      rcases hm₂ with ⟨hsm2, hb2⟩
      have hmi1 : reachMat B m₁ i = true := by
        simp only [inSCC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hi hsm1
        rcases hi with rfl | ⟨hij, hji⟩ <;> rcases hsm1 with rfl | ⟨hm1j, hjm1⟩
        · exact reachMat_of_ne_zero (by rw [hb1]; decide)
        · exact hm1j
        · exact hji
        · exact reachMat_trans hm1j hji
      have hmi2 : reachMat B m₂ i = true := by
        simp only [inSCC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hi hsm2
        rcases hi with rfl | ⟨hij, hji⟩ <;> rcases hsm2 with rfl | ⟨hm2j, hjm2⟩
        · exact reachMat_of_ne_zero (by rw [hb2]; decide)
        · exact hm2j
        · exact hji
        · exact reachMat_trans hm2j hji
      exact (of_hasBranchingCycle_false hbc).2 i m₁ m₂ (by rw [hb1]; decide) (by rw [hb2]; decide) hmi1 hmi2
    have hcnt := list_countP_le_one_of_nodup (List.finRange n) (List.nodup_finRange n) _ huniq
    calc _ ≤ 1 * (s i).length := Nat.mul_le_mul_right _ hcnt
      _ = (s i).length := Nat.one_mul _
  · have hzero : ((List.finRange n).map fun m =>
        if inSCC m && inSCC i && (B i m == .one) then (s i).length else 0).sum = 0 := by
      have : ((List.finRange n).map fun m =>
          if inSCC m && inSCC i && (B i m == .one) then (s i).length else 0) =
          (List.finRange n).map fun _ => 0 :=
        List.map_congr_left fun m _ => by simp [hi]
      rw [this, sum_list_const_eq, Nat.mul_zero]
    simp [hi]

/-- Step-length increase bound across one loop body iteration for an SCC. -/
theorem loop_scc_stepInc_bound {n : Nat} {body : StackStmt n}
    (hbc : hasBranchingCycle (dfAnalyze body).mat = false) (j : Fin n)
    {s : StackState n} {t' E : Nat}
    (hEarlier : ∀ u : Fin n, reachMat (dfAnalyze body).mat u j = true →
      reachMat (dfAnalyze body).mat j u = false → (iterEval body t' s u).length ≤ E)
    {m : Fin n}
    (hm : m = j ∨ (reachMat (dfAnalyze body).mat m j = true ∧
      reachMat (dfAnalyze body).mat j m = true)) :
    let B := (dfAnalyze body).mat
    linSum B m (iterEval body t' s) ≤
      (if isSingletonSCC B j then (iterEval body t' s m).length else
        ((List.finRange n).map fun i =>
          if ((i == j) || (reachMat B i j && reachMat B j i)) && (B i m == .one)
          then (iterEval body t' s i).length else 0).sum) + n * E ∧
    polySum B m (iterEval body t' s) ≤ n * E := by
  intro B
  have hlin_earlier : ∀ i : Fin n,
      (if !(((i == j) || (reachMat B i j && reachMat B j i))) && (B i m == .one)
        then (iterEval body t' s i).length else 0) ≤ E := by
    intro i
    by_cases hc : (!((i == j) || (reachMat B i j && reachMat B j i)) && (B i m == .one)) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_eq_eq_false_and_eq_false,
        beq_iff_eq, Bool.and_eq_false_eq_eq_false_or_eq_false] at hc
      have him : B i m ≠ .zero := by simp [hc.2]
      have hij : reachMat B i j = true := by
        rcases hm with rfl | ⟨hmj, _⟩
        · exact reachMat_of_ne_zero him
        · exact reachMat_step_left him hmj
      have hji : reachMat B j i = false := by
        rcases hc.1.2 with h1 | h2
        · exfalso; rw [hij] at h1; cases h1
        · exact h2
      exact hEarlier i hij hji
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
  have htail_le : ((List.finRange n).map fun i =>
      if !((i == j) || (reachMat B i j && reachMat B j i)) && (B i m == .one)
      then (iterEval body t' s i).length else 0).sum ≤ n * E := by
    calc _ ≤ ((List.finRange n).map fun _ => E).sum := sum_finRange_map_le _ _ hlin_earlier
      _ = n * E := by rw [sum_list_const_eq, List.length_finRange]
  constructor
  · unfold linSum
    by_cases hs : isSingletonSCC B j = true
    · have hmj : m = j := by
        rcases hm with rfl | ⟨hmj, hjm⟩
        · rfl
        · unfold isSingletonSCC at hs
          simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
            Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false, beq_iff_eq,
            true_implies] at hs
          rcases hs m with hbad | heq
          · rcases hbad with h1 | h2 <;> simp_all [B]
          · exact heq
      subst hmj; simp only [hs, ↓reduceIte]
      have hp : ∀ i : Fin n,
          (if B i m == .one then (iterEval body t' s i).length else 0) ≤
          (if i = m then (iterEval body t' s m).length else 0) +
          (if !((i == m) || (reachMat B i m && reachMat B m i)) && (B i m == .one)
            then (iterEval body t' s i).length else 0) := by
        intro i
        by_cases him : i = m
        · subst him; by_cases hb : (B i i == .one) = true <;> simp [hb]
        · have hnot : ¬ (reachMat B i m = true ∧ reachMat B m i = true) := by
            rintro ⟨h1, h2⟩; unfold isSingletonSCC at hs
            simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
              Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false, beq_iff_eq,
              true_implies] at hs
            rcases hs i with hbad | heq
            · rcases hbad with h1f | h2f <;> simp_all
            · exact him heq
          have hbf : ((i == m) || (reachMat B i m && reachMat B m i)) = false := by
            simp only [Bool.or_eq_false_eq_eq_false_and_eq_false,
              Bool.and_eq_false_eq_eq_false_or_eq_false]
            refine ⟨beq_false_of_ne him, ?_⟩
            by_cases h1 : reachMat B i m = true
            · right; by_contra h2; exact hnot ⟨h1, Bool.eq_true_of_not_eq_false h2⟩
            · left; exact Bool.eq_false_iff.mpr h1
          simp [him, hbf]
      have hsum := sum_finRange_map_le _ _ hp
      rw [sum_list_map_add] at hsum
      have hsingle : ((List.finRange n).map fun i =>
          if i = m then (iterEval body t' s m).length else 0).sum =
          (iterEval body t' s m).length := sum_finRange_single_ite m _
      omega
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hsplit : ((List.finRange n).map fun i =>
          if B i m == .one then (iterEval body t' s i).length else 0).sum ≤
          ((List.finRange n).map fun i =>
            if ((i == j) || (reachMat B i j && reachMat B j i)) && (B i m == .one)
            then (iterEval body t' s i).length else 0).sum +
          ((List.finRange n).map fun i =>
            if !((i == j) || (reachMat B i j && reachMat B j i)) && (B i m == .one)
            then (iterEval body t' s i).length else 0).sum := by
        rw [← sum_list_map_add]
        apply sum_finRange_map_le; intro i
        by_cases h1 : ((i == j) || (reachMat B i j && reachMat B j i)) = true <;>
          by_cases h2 : (B i m == .one) = true <;> simp [h1, h2]
      omega
  · unfold polySum
    have hpoly_i : ∀ i : Fin n,
        (if B i m == .inf then (iterEval body t' s i).length else 0) ≤ E := by
      intro i
      by_cases hinf : (B i m == .inf) = true
      · simp only [hinf, ↓reduceIte]
        have hi_eq : B i m = .inf := beq_iff_eq.mp hinf
        have hij : reachMat B i j = true := by
          rcases hm with rfl | ⟨hmj, _⟩
          · exact reachMat_of_ne_zero (by rw [hi_eq]; decide)
          · exact reachMat_step_left (by rw [hi_eq]; decide) hmj
        have hji : reachMat B j i = false := by
          by_contra hjt; have hj_eq := Bool.eq_true_of_not_eq_false hjt
          have hmi : reachMat B m i = true := by
            rcases hm with rfl | ⟨hmj, _⟩
            · exact hj_eq
            · exact reachMat_trans hmj hj_eq
          exact (of_hasBranchingCycle_false hbc).1 i m hmi hi_eq
        exact hEarlier i hij hji
      · simp [hinf]
    calc _ ≤ ((List.finRange n).map fun _ => E).sum := sum_finRange_map_le _ _ hpoly_i
      _ = n * E := by rw [sum_list_const_eq, List.length_finRange]

/-- Step-length bound for a singleton SCC with no earlier dependency. -/
theorem loop_singleton_noDep_step_aux {n : Nat} {body : StackStmt n}
    (hbc : hasBranchingCycle (dfAnalyze body).mat = false) (j : Fin n)
    (hndep : hasDepOnEarlierOrConst (dfAnalyze body).mat (dfAnalyze body).constPush j = false)
    (u : StackState n) :
    (dfAnalyze body).constPush j = false ∧
    polySum (dfAnalyze body).mat j u = 0 ∧
    linSum (dfAnalyze body).mat j u ≤ (u j).length := by
  let B := (dfAnalyze body).mat
  let C := (dfAnalyze body).constPush
  change C j = false ∧ polySum B j u = 0 ∧ linSum B j u ≤ (u j).length
  have hnd := hndep
  unfold hasDepOnEarlierOrConst cReach at hnd
  simp only [Bool.or_eq_false_eq_eq_false_and_eq_false, List.any_eq_false,
    Bool.and_eq_true, bne_iff_ne, ne_eq, not_and] at hnd
  have hall_i : ∀ i : Fin n, B i j ≠ .zero → i = j := by
    intro i him; by_contra hne
    exact hnd.2 i (List.mem_finRange i) hne (reachMat_of_ne_zero him)
  refine ⟨hnd.1.1, ?_, ?_⟩
  · unfold polySum
    have hz : ∀ i : Fin n, (if B i j == .inf then (u i).length else 0) = 0 := by
      intro i
      by_cases hi : B i j = .inf
      · have hij := hall_i i (by rw [hi]; decide); subst hij; exfalso
        dsimp only [B] at hi
        exact (of_hasBranchingCycle_false hbc).1 i i (reachMat_of_ne_zero (by rw [hi]; decide)) hi
      · simp [hi]
    calc _ = ((List.finRange n).map fun _ => 0).sum := by congr 1; exact List.map_congr_left fun i _ => hz i
      _ = 0 := by rw [sum_list_const_eq, Nat.mul_zero]
  · unfold linSum
    calc ((List.finRange n).map fun i => if B i j == .one then (u i).length else 0).sum
        ≤ ((List.finRange n).map fun i => if i = j then (u j).length else 0).sum := by
          apply sum_finRange_map_le; intro i
          by_cases hij : i = j
          · subst hij; by_cases hb1 : B i i = .one <;> simp [hb1]
          · have hb0 : B i j = .zero := by by_contra hnz; exact hij (hall_i i hnz)
            simp [hb0]
      _ = (u j).length := sum_finRange_single_ite j _

/-- Step-length bound for a general SCC with no earlier dependency. -/
theorem loop_scc_noDep_step_aux {n : Nat} {body : StackStmt n}
    (hbc : hasBranchingCycle (dfAnalyze body).mat = false) (j m : Fin n)
    (hnot_scc : sccHasDep (dfAnalyze body).mat (dfAnalyze body).constPush j = false)
    (hm : ((m == j) || (reachMat (dfAnalyze body).mat m j && reachMat (dfAnalyze body).mat j m)) = true)
    (u : StackState n) :
    let B := (dfAnalyze body).mat
    let inSCC : Fin n → Bool := fun i => (i == j) || (reachMat B i j && reachMat B j i)
    (dfAnalyze body).constPush m = false ∧
    polySum B m u = 0 ∧
    linSum B m u ≤ ((List.finRange n).map fun i => if inSCC i && (B i m == .one) then (u i).length else 0).sum := by
  intro B inSCC
  let C := (dfAnalyze body).constPush
  have hm_not : hasDepOnEarlierOrConst B C m = false := by
    unfold sccHasDep at hnot_scc
    simp only [Bool.or_eq_false_eq_eq_false_and_eq_false, List.any_eq_false, Bool.and_eq_true, not_and] at hnot_scc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with rfl | ⟨hmj, hjm⟩
    · exact hnot_scc.1
    · exact Bool.eq_false_iff.mpr (hnot_scc.2 m (List.mem_finRange m) ⟨hmj, hjm⟩)
  simp only [hasDepOnEarlierOrConst, Bool.or_eq_false_eq_eq_false_and_eq_false,
    List.any_eq_false, Bool.and_eq_true, bne_iff_ne, ne_eq, not_and] at hm_not
  have hcm : C m = false := by
    have hcr := hm_not.1; unfold cReach at hcr
    simp only [Bool.or_eq_false_eq_eq_false_and_eq_false] at hcr; exact hcr.1
  have hall_in : ∀ i : Fin n, B i m ≠ .zero → inSCC i = true := fun i him => by
    have heq : i = m := by
      by_contra hne; exact hm_not.2 i (List.mem_finRange i) hne (reachMat_of_ne_zero him)
    subst heq; exact hm
  refine ⟨hcm, ?_, ?_⟩
  · unfold polySum
    have hz : ∀ i : Fin n, (if B i m == .inf then (u i).length else 0) = 0 := by
      intro i
      by_cases hi : B i m = .inf
      · exfalso
        have hmi : reachMat B m i = true := by
          have him := hall_in i (by rw [hi]; decide)
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
          simp only [inSCC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at him
          rcases hm with rfl | ⟨hmj, _⟩ <;> rcases him with rfl | ⟨_, hji⟩
          · exact reachMat_of_ne_zero (by rw [hi]; decide)
          · exact hji
          · exact hmj
          · exact reachMat_trans hmj hji
        exact (of_hasBranchingCycle_false hbc).1 i m hmi hi
      · simp [hi]
    calc _ = ((List.finRange n).map fun _ => 0).sum := by congr 1; exact List.map_congr_left fun i _ => hz i
      _ = 0 := by rw [sum_list_const_eq, Nat.mul_zero]
  · unfold linSum; apply sum_finRange_map_le; intro i
    by_cases h1 : (B i m == .one) = true
    · have hi_in := hall_in i (by simp [beq_iff_eq.mp h1]); simp [h1, hi_in]
    · simp [h1]

private theorem polyDF_loop {n : Nat} (r : Fin n) {body : StackStmt n}
    (hb : PolyDFSpec body) (hbc : hasBranchingCycle (dfAnalyze body).mat = false) :
    PolyDFSpec (.loop r body) := by
  rcases hb with ⟨wb⟩
  let df := dfAnalyze body
  let B := df.mat
  let C := df.constPush
  let df' := loopDFAnalysis r df
  let M' := df'.mat
  -- By induction on `rank`, build a uniform `(cR, dR)` valid for all `j` with `reachEqCount B j ≤ rank`
  have hRank : ∀ rank : Nat, ∃ cR dR : Nat, ∀ j : Fin n, reachEqCount B j ≤ rank →
      ∀ (s : StackState n) (t : Nat), t ≤ (s r).length →
      (iterEval body t s j).length ≤
        linSum M' j s + polySum M' j s * (cR * (polySum M' j s + 1) ^ dR) := by
    intro rank
    induction rank with
    | zero =>
        refine ⟨0, 0, fun j hj => ?_⟩
        exfalso
        have hpos := reachEqCount_pos B j
        omega
    | succ rk ih =>
        obtain ⟨cPrev, dPrev, hPrev⟩ := ih
        -- Combined per-step increment polynomial over `polySum M' j s` for any earlier vertex `u`
        let cStepInc := n * (1 + cPrev) +
          n * (1 + cPrev + 1) * wb.cOut * (n * (1 + cPrev + 1) + 1) ^ wb.dOut + wb.kConst
        let dStepInc := max dPrev (dPrev + (dPrev + 1) * wb.dOut)
        let cNew := max cPrev (n * cStepInc + 1)
        let dNew := max dPrev (dStepInc + 1)
        refine ⟨cNew, dNew, fun j hj s t ht => ?_⟩
        by_cases hle_rk : reachEqCount B j ≤ rk
        · have hprev := hPrev j hle_rk s t ht
          have hc : cPrev ≤ cNew := le_max_left _ _
          have hd : dPrev ≤ dNew := le_max_left _ _
          have hpow : (polySum M' j s + 1) ^ dPrev ≤ (polySum M' j s + 1) ^ dNew :=
            Nat.pow_le_pow_right (Nat.succ_pos _) hd
          have hmul := Nat.mul_le_mul_left (polySum M' j s) (Nat.mul_le_mul hc hpow)
          omega
        · -- Now `j` has `reachEqCount B j = rk + 1`
          have earlierBound : ∀ (u : Fin n) (t' : Nat), t' ≤ (s r).length →
              reachMat B u j = true → reachMat B j u = false →
              (iterEval body t' s u).length ≤
                polySum M' j s * ((1 + cPrev) * (polySum M' j s + 1) ^ dPrev) := by
            intro u t' ht' huj hju
            have hlt : reachEqCount B u ≤ rk := by
              have := reachEqCount_lt_of_strict B huj hju
              omega
            have hu := hPrev u hlt s t' ht'
            have hsum_le : linSum M' u s + polySum M' u s ≤ polySum M' j s := by
              unfold linSum polySum
              rw [← sum_list_map_add]
              apply sum_finRange_map_le
              intro w
              by_cases hw : M' w u = .zero
              · simp [hw]
              · have hinf : M' w j = .inf := loopDFAnalysis_strict_lift r df hbc huj hju hw
                cases hwu : M' w u <;> simp [hinf]
            have hlin_le : linSum M' u s ≤ polySum M' j s := Nat.le_trans (Nat.le_add_right _ _) hsum_le
            have hpoly_le : polySum M' u s ≤ polySum M' j s := Nat.le_trans (Nat.le_add_left _ _) hsum_le
            have h1p : 1 ≤ (polySum M' j s + 1) ^ dPrev := Nat.one_le_pow _ _ (Nat.succ_pos _)
            have hL : linSum M' u s ≤ polySum M' j s * (polySum M' j s + 1) ^ dPrev :=
              Nat.le_trans hlin_le (Nat.le_mul_of_pos_right _ h1p)
            have hP : polySum M' u s * (cPrev * (polySum M' u s + 1) ^ dPrev) ≤
                polySum M' j s * (cPrev * (polySum M' j s + 1) ^ dPrev) := poly_mono_eval hpoly_le
            calc (iterEval body t' s u).length
                ≤ linSum M' u s + polySum M' u s * (cPrev * (polySum M' u s + 1) ^ dPrev) := hu
              _ ≤ polySum M' j s * (polySum M' j s + 1) ^ dPrev +
                    polySum M' j s * (cPrev * (polySum M' j s + 1) ^ dPrev) := Nat.add_le_add hL hP
              _ = polySum M' j s * ((1 + cPrev) * (polySum M' j s + 1) ^ dPrev) := by
                    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
          have stepIncBound : ∀ (m : Fin n) (t' : Nat), t' ≤ (s r).length →
              ((m = j) ∨ (reachMat B m j = true ∧ reachMat B j m = true)) →
              linSum B m (iterEval body t' s) ≤
                (if isSingletonSCC B j then (iterEval body t' s m).length else
                  ((List.finRange n).map fun i =>
                    if ((i == j) || (reachMat B i j && reachMat B j i)) && (B i m == .one)
                    then (iterEval body t' s i).length else 0).sum) +
                polySum M' j s * (n * (1 + cPrev) * (polySum M' j s + 1) ^ dPrev) ∧
              polySum B m (iterEval body t' s) ≤
                polySum M' j s * (n * (1 + cPrev) * (polySum M' j s + 1) ^ dPrev) := by
            intro m t' ht' hm
            have hb := loop_scc_stepInc_bound hbc j (fun u huj hju => earlierBound u t' ht' huj hju) hm
            have heq : n * (polySum M' j s * ((1 + cPrev) * (polySum M' j s + 1) ^ dPrev)) =
                polySum M' j s * (n * (1 + cPrev) * (polySum M' j s + 1) ^ dPrev) := by ac_rfl
            simpa [B, heq] using hb
          -- Combined per-iteration step bound for any `m` in `j`'s SCC
          have mStepBound : ∀ (m : Fin n) (t' : Nat), t' < (s r).length →
              ((m = j) ∨ (reachMat B m j = true ∧ reachMat B j m = true)) →
              (iterEval body (t' + 1) s m).length ≤
                (if isSingletonSCC B j then (iterEval body t' s m).length else
                  ((List.finRange n).map fun i =>
                    if ((i == j) || (reachMat B i j && reachMat B j i)) && (B i m == .one)
                    then (iterEval body t' s i).length else 0).sum) +
                cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1) := by
            intro m t' ht' hm
            simp only [iterEval]
            have hout := wb.out_le (iterEval body t' s) m
            obtain ⟨hL, hP⟩ := stepIncBound m t' (Nat.le_of_lt ht') hm
            have hP1 : polySum B m (iterEval body t' s) ≤
                polySum M' j s * ((n * (1 + cPrev + 1)) * (polySum M' j s + 1) ^ dPrev) := by
              refine Nat.le_trans hP (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n (by omega))))
            have hP' := poly_compose_mul (c2 := wb.cOut) (d2 := wb.dOut) hP1
            have hk_le : (if C m then wb.kConst else 0) ≤ wb.kConst := by
              by_cases hc : C m = true <;> simp [hc]
            have h1pow : 1 ≤ (polySum M' j s + 1) ^ (dStepInc + 1) :=
              Nat.one_le_pow _ _ (Nat.succ_pos _)
            have hd1 : polySum M' j s * (polySum M' j s + 1) ^ dPrev ≤
                (polySum M' j s + 1) ^ (dStepInc + 1) := by
              have hle_d : (polySum M' j s + 1) ^ dPrev ≤ (polySum M' j s + 1) ^ dStepInc :=
                Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
              calc polySum M' j s * (polySum M' j s + 1) ^ dPrev
                  ≤ (polySum M' j s + 1) * (polySum M' j s + 1) ^ dStepInc :=
                      Nat.mul_le_mul (Nat.le_succ _) hle_d
                _ = (polySum M' j s + 1) ^ (dStepInc + 1) := by rw [Nat.pow_succ]; ac_rfl
            have hd2 : polySum M' j s * (polySum M' j s + 1) ^ (dPrev + (dPrev + 1) * wb.dOut) ≤
                (polySum M' j s + 1) ^ (dStepInc + 1) := by
              have hle_d : (polySum M' j s + 1) ^ (dPrev + (dPrev + 1) * wb.dOut) ≤
                  (polySum M' j s + 1) ^ dStepInc :=
                Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
              calc polySum M' j s * (polySum M' j s + 1) ^ (dPrev + (dPrev + 1) * wb.dOut)
                  ≤ (polySum M' j s + 1) * (polySum M' j s + 1) ^ dStepInc :=
                      Nat.mul_le_mul (Nat.le_succ _) hle_d
                _ = (polySum M' j s + 1) ^ (dStepInc + 1) := by rw [Nat.pow_succ]; ac_rfl
            have ht1 : polySum M' j s * (n * (1 + cPrev) * (polySum M' j s + 1) ^ dPrev) ≤
                n * (1 + cPrev) * (polySum M' j s + 1) ^ (dStepInc + 1) := by
              calc _ = n * (1 + cPrev) * (polySum M' j s * (polySum M' j s + 1) ^ dPrev) := by ac_rfl
                _ ≤ n * (1 + cPrev) * (polySum M' j s + 1) ^ (dStepInc + 1) :=
                    Nat.mul_le_mul_left _ hd1
            have ht2 : polySum M' j s * (n * (1 + cPrev + 1) * wb.cOut *
                  (n * (1 + cPrev + 1) + 1) ^ wb.dOut *
                  (polySum M' j s + 1) ^ (dPrev + (dPrev + 1) * wb.dOut)) ≤
                (n * (1 + cPrev + 1) * wb.cOut * (n * (1 + cPrev + 1) + 1) ^ wb.dOut) *
                  (polySum M' j s + 1) ^ (dStepInc + 1) := by
              calc _ = (n * (1 + cPrev + 1) * wb.cOut * (n * (1 + cPrev + 1) + 1) ^ wb.dOut) *
                    (polySum M' j s * (polySum M' j s + 1) ^ (dPrev + (dPrev + 1) * wb.dOut)) := by ac_rfl
                _ ≤ _ := Nat.mul_le_mul_left _ hd2
            have ht3 : (if C m then wb.kConst else 0) ≤ wb.kConst * (polySum M' j s + 1) ^ (dStepInc + 1) :=
              Nat.le_trans hk_le (Nat.le_mul_of_pos_right _ h1pow)
            have hsum_inc : polySum M' j s * (n * (1 + cPrev) * (polySum M' j s + 1) ^ dPrev) +
                polySum B m (iterEval body t' s) *
                  (wb.cOut * (polySum B m (iterEval body t' s) + 1) ^ wb.dOut) +
                (if C m then wb.kConst else 0) ≤
                cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1) := by
              dsimp only [cStepInc]
              simp only [Nat.add_mul]
              omega
            have hout' : (evalStackStmt body (iterEval body t' s) m).length ≤
                linSum B m (iterEval body t' s) +
                polySum B m (iterEval body t' s) *
                  (wb.cOut * (polySum B m (iterEval body t' s) + 1) ^ wb.dOut) +
                (if C m then wb.kConst else 0) := hout
            omega
          -- Split on `isSingletonSCC B j` and `hasDepOnEarlierOrConst` / `sccHasDep`
          by_cases hs : isSingletonSCC B j = true
          · by_cases hdep : hasDepOnEarlierOrConst B C j = true
            · -- Singleton SCC with dependency: linear in `j` (or poly if `j = r`) + `t * inc`
              have hr_inf : M' r j = .inf := by
                dsimp only [M', df', loopDFAnalysis, df, B, C] at hbc hs hdep ⊢
                simp only [hbc, Bool.false_eq_true, ↓reduceIte, hs, hdep]
                by_cases hrj : r = j
                · subst hrj; simp
                · have hne : (r == j) = false := beq_false_of_ne hrj
                  simp [hne]
              have hsr_le : (s r).length ≤ polySum M' j s := by
                unfold polySum
                simpa [hr_inf] using list_sum_le_of_mem_finRange r
                  (fun i => if M' i j == .inf then (s i).length else 0)
              have hiter_j : ∀ t' : Nat, t' ≤ (s r).length →
                  (iterEval body t' s j).length ≤
                    (s j).length + t' * (cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) := by
                intro t' ht'
                induction t' with
                | zero => simp [iterEval]
                | succ t' iht' =>
                    have hprev_t := iht' (Nat.le_trans (Nat.le_succ t') ht')
                    have hstep := mStepBound j t' ht' (Or.inl rfl)
                    simp only [hs, ↓reduceIte] at hstep
                    rw [Nat.succ_mul]
                    omega
              have ht_bound : t * (cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) ≤
                  polySum M' j s * (cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) :=
                Nat.mul_le_mul_right _ (Nat.le_trans ht hsr_le)
              have hiter := hiter_j t ht
              have hpow_d : (polySum M' j s + 1) ^ (dStepInc + 1) ≤ (polySum M' j s + 1) ^ dNew :=
                Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
              have h1pow_d : 1 ≤ (polySum M' j s + 1) ^ dNew := Nat.one_le_pow _ _ (Nat.succ_pos _)
              by_cases hjr : j = r
              · subst hjr
                have hle_fin : (s j).length + t * (cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) ≤
                    polySum M' j s * (cNew * (polySum M' j s + 1) ^ dNew) := by
                  have hs_p : (s j).length ≤ polySum M' j s * (1 * (polySum M' j s + 1) ^ dNew) := by
                    rw [Nat.one_mul]; exact Nat.le_trans hsr_le (Nat.le_mul_of_pos_right _ h1pow_d)
                  have ht_p : t * (cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) ≤
                      polySum M' j s * (cStepInc * (polySum M' j s + 1) ^ dNew) :=
                    Nat.le_trans ht_bound (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_d))
                  have hc_le : cStepInc + 1 ≤ cNew := by
                    dsimp only [cNew]
                    have : 1 ≤ n := Fin.pos j
                    have : cStepInc ≤ n * cStepInc := Nat.le_mul_of_pos_left cStepInc this
                    omega
                  calc (s j).length + t * (cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1))
                      ≤ polySum M' j s * (1 * (polySum M' j s + 1) ^ dNew) +
                        polySum M' j s * (cStepInc * (polySum M' j s + 1) ^ dNew) := Nat.add_le_add hs_p ht_p
                    _ = polySum M' j s * ((cStepInc + 1) * (polySum M' j s + 1) ^ dNew) := by
                        rw [← Nat.mul_add, ← Nat.add_mul, Nat.add_comm 1 cStepInc]
                    _ ≤ polySum M' j s * (cNew * (polySum M' j s + 1) ^ dNew) :=
                        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc_le)
                exact Nat.le_trans hiter (Nat.le_trans hle_fin (Nat.le_add_left _ _))
              · have hs_lin : (s j).length ≤ linSum M' j s := by
                  unfold linSum
                  have hjj : M' j j = .one := by
                    dsimp only [M', df', loopDFAnalysis, df, B] at hbc hs ⊢
                    have hne : (j == r) = false := beq_false_of_ne hjr
                    simp [hbc, hs, hne]
                  simpa [hjj] using list_sum_le_of_mem_finRange j
                    (fun i => if M' i j == .one then (s i).length else 0)
                have hc_le : cStepInc ≤ cNew := by
                  dsimp only [cNew]
                  have : 1 ≤ n := Fin.pos j
                  have : cStepInc ≤ n * cStepInc := Nat.le_mul_of_pos_left cStepInc this
                  omega
                have ht_p : t * (cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) ≤
                    polySum M' j s * (cNew * (polySum M' j s + 1) ^ dNew) :=
                  Nat.le_trans ht_bound (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc_le hpow_d))
                omega
            · -- Singleton SCC with NO dependency: `(iterEval body t s j).length ≤ (s j).length`
              have hconst_j : ∀ t' : Nat, (iterEval body t' s j).length ≤ (s j).length := by
                intro t'
                induction t' with
                | zero => exact le_rfl
                | succ t' iht' =>
                    simp only [iterEval]
                    obtain ⟨hcj, hpoly0, hlin_j⟩ :=
                      loop_singleton_noDep_step_aux hbc j (Bool.eq_false_iff.mpr hdep) (iterEval body t' s)
                    have hout : (evalStackStmt body (iterEval body t' s) j).length ≤
                        linSum B j (iterEval body t' s) +
                        polySum B j (iterEval body t' s) *
                          (wb.cOut * (polySum B j (iterEval body t' s) + 1) ^ wb.dOut) +
                        (if C j then wb.kConst else 0) :=
                      wb.out_le (iterEval body t' s) j
                    dsimp only [df, B, C] at hout
                    simp only [hcj, Bool.false_eq_true, ↓reduceIte, hpoly0, Nat.zero_mul,
                      Nat.add_zero] at hout
                    exact Nat.le_trans hout (Nat.le_trans hlin_j iht')
              have hlin_sj : (s j).length ≤ linSum M' j s := by
                unfold linSum
                have hndep := Bool.eq_false_iff.mpr hdep
                have hjj : M' j j = .one := by
                  dsimp only [M', df', loopDFAnalysis, df, B, C] at hbc hs hndep ⊢
                  simp [hbc, hs, hndep]
                simpa [hjj] using list_sum_le_of_mem_finRange j
                  (fun i => if M' i j == .one then (s i).length else 0)
              exact Nat.le_trans (hconst_j t) (Nat.le_trans hlin_sj (Nat.le_add_right _ _))
          · -- Non-singleton SCC (`isSingletonSCC B j = false`)
            let inSCC : Fin n → Bool := fun m => (m == j) || (reachMat B m j && reachMat B j m)
            let sccSum : StackState n → Nat := fun u =>
              ((List.finRange n).map fun m => if inSCC m then (u m).length else 0).sum
            have hscc_s_le : sccSum s ≤ polySum M' j s := by
              unfold sccSum polySum
              apply sum_finRange_map_le
              intro m
              by_cases hm : inSCC m = true
              · have hm_inf : M' m j = .inf := by
                  dsimp only [M', df', loopDFAnalysis, df, B] at hbc hs ⊢
                  simp only [hbc, Bool.false_eq_true, ↓reduceIte, hs]
                  simp only [inSCC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
                  dsimp only [df, B] at hm
                  rcases hm with rfl | ⟨hmj, _⟩
                  · simp
                  · simp [hmj]
                simp [hm, hm_inf]
              · simp [hm]
            have hj_le_scc : ∀ u : StackState n, (u j).length ≤ sccSum u := by
              intro u
              unfold sccSum
              have hji : inSCC j = true := by simp [inSCC]
              simpa [hji] using list_sum_le_of_mem_finRange j
                (fun m => if inSCC m then (u m).length else 0)
            by_cases hscc_dep : sccHasDep B C j = true
            · have hr_inf : M' r j = .inf := by
                dsimp only [M', df', loopDFAnalysis, df, B, C] at hbc hs hscc_dep ⊢
                simp [hbc, hs, hscc_dep]
              have hsr_le : (s r).length ≤ polySum M' j s := by
                unfold polySum
                simpa [hr_inf] using list_sum_le_of_mem_finRange r
                  (fun i => if M' i j == .inf then (s i).length else 0)
              have hscc_iter : ∀ t' : Nat, t' ≤ (s r).length →
                  sccSum (iterEval body t' s) ≤
                    sccSum s + t' * (n * cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) := by
                intro t' ht'
                induction t' with
                | zero => simp [iterEval]
                | succ t' iht' =>
                    have hprev_t := iht' (Nat.le_trans (Nat.le_succ t') ht')
                    have hstep_sum : sccSum (iterEval body (t' + 1) s) ≤
                        ((List.finRange n).map fun m =>
                          if inSCC m then
                            ((List.finRange n).map fun i =>
                              if inSCC i && (B i m == .one) then (iterEval body t' s i).length else 0).sum +
                              cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)
                          else 0).sum := by
                      unfold sccSum
                      apply sum_finRange_map_le
                      intro m
                      by_cases hm : inSCC m = true
                      · simp only [hm, ↓reduceIte]
                        have hm' : m = j ∨ (reachMat B m j = true ∧ reachMat B j m = true) := by
                          simpa [inSCC] using hm
                        have hb := mStepBound m t' ht' hm'
                        simpa [hs, inSCC] using hb
                      · simp [hm]
                    have hsplit_sum : ((List.finRange n).map fun m =>
                        if inSCC m then
                          ((List.finRange n).map fun i =>
                            if inSCC i && (B i m == .one) then (iterEval body t' s i).length else 0).sum +
                            cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)
                        else 0).sum ≤
                        sccSum (iterEval body t' s) +
                          n * cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1) := by
                      have hrewrite : ((List.finRange n).map fun m =>
                          if inSCC m then
                            ((List.finRange n).map fun i =>
                              if inSCC i && (B i m == .one) then (iterEval body t' s i).length else 0).sum +
                              cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)
                          else 0).sum =
                          ((List.finRange n).map fun m =>
                            if inSCC m then
                              ((List.finRange n).map fun i =>
                                if inSCC i && (B i m == .one) then (iterEval body t' s i).length else 0).sum
                            else 0).sum +
                          ((List.finRange n).map fun m =>
                            if inSCC m then cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1) else 0).sum := by
                        rw [← sum_list_map_add]
                        congr 1
                        exact List.map_congr_left fun m _ => by by_cases hm : inSCC m = true <;> simp [hm]
                      rw [hrewrite]
                      have hexch := polyDF_loop_scc_sum_exchange B hbc j (iterEval body t' s)
                      have hconst_n : ((List.finRange n).map fun m =>
                          if inSCC m then cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1) else 0).sum ≤
                          n * (cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) :=
                        sum_finRange_const_le _ _
                      rw [← Nat.mul_assoc] at hconst_n
                      exact Nat.add_le_add hexch hconst_n
                    rw [Nat.succ_mul]
                    omega
              have hiter_j := Nat.le_trans (hj_le_scc (iterEval body t s)) (hscc_iter t ht)
              have ht_bound : t * (n * cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) ≤
                  polySum M' j s * (n * cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) :=
                Nat.mul_le_mul_right _ (Nat.le_trans ht hsr_le)
              have hpow_d : (polySum M' j s + 1) ^ (dStepInc + 1) ≤ (polySum M' j s + 1) ^ dNew :=
                Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
              have h1pow_d : 1 ≤ (polySum M' j s + 1) ^ dNew := Nat.one_le_pow _ _ (Nat.succ_pos _)
              have hs_p : sccSum s ≤ polySum M' j s * (1 * (polySum M' j s + 1) ^ dNew) := by
                rw [Nat.one_mul]; exact Nat.le_trans hscc_s_le (Nat.le_mul_of_pos_right _ h1pow_d)
              have ht_p : t * (n * cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) ≤
                  polySum M' j s * (n * cStepInc * (polySum M' j s + 1) ^ dNew) :=
                Nat.le_trans ht_bound (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_d))
              have hc_le : n * cStepInc + 1 ≤ cNew := le_max_right _ _
              have hfin : sccSum s + t * (n * cStepInc * (polySum M' j s + 1) ^ (dStepInc + 1)) ≤
                  polySum M' j s * (cNew * (polySum M' j s + 1) ^ dNew) := by
                calc _ ≤ polySum M' j s * (1 * (polySum M' j s + 1) ^ dNew) +
                        polySum M' j s * (n * cStepInc * (polySum M' j s + 1) ^ dNew) :=
                      Nat.add_le_add hs_p ht_p
                  _ = polySum M' j s * ((n * cStepInc + 1) * (polySum M' j s + 1) ^ dNew) := by
                      rw [← Nat.mul_add, ← Nat.add_mul, Nat.add_comm 1 (n * cStepInc)]
                  _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc_le)
              exact Nat.le_trans hiter_j (Nat.le_trans hfin (Nat.le_add_left _ _))
            · -- Non-singleton SCC with NO dependency: `sccSum` never increases
              have hscc_const : ∀ t' : Nat, sccSum (iterEval body t' s) ≤ sccSum s := by
                intro t'
                induction t' with
                | zero => exact le_rfl
                | succ t' iht' =>
                    have hnot_scc : sccHasDep B C j = false := Bool.eq_false_iff.mpr hscc_dep
                    have hstep_sum : sccSum (iterEval body (t' + 1) s) ≤
                        ((List.finRange n).map fun m =>
                          if inSCC m then
                            ((List.finRange n).map fun i =>
                              if inSCC i && (B i m == .one) then (iterEval body t' s i).length else 0).sum
                          else 0).sum := by
                      unfold sccSum
                      apply sum_finRange_map_le
                      intro m
                      by_cases hm : inSCC m = true
                      · simp only [hm, ↓reduceIte, iterEval]
                        obtain ⟨hcm, hpoly0, hlin_m⟩ :=
                          loop_scc_noDep_step_aux hbc j m hnot_scc hm (iterEval body t' s)
                        have hout : (evalStackStmt body (iterEval body t' s) m).length ≤
                            linSum B m (iterEval body t' s) +
                            polySum B m (iterEval body t' s) *
                              (wb.cOut * (polySum B m (iterEval body t' s) + 1) ^ wb.dOut) +
                            (if C m then wb.kConst else 0) :=
                          wb.out_le (iterEval body t' s) m
                        dsimp only [df, B, C] at hout
                        simp only [hcm, Bool.false_eq_true, ↓reduceIte, hpoly0, Nat.zero_mul,
                          Nat.add_zero] at hout
                        exact Nat.le_trans hout hlin_m
                      · simp [hm]
                    exact Nat.le_trans hstep_sum
                      (Nat.le_trans (polyDF_loop_scc_sum_exchange B hbc j (iterEval body t' s)) iht')
              have h1pow_d : 1 ≤ (polySum M' j s + 1) ^ dNew := Nat.one_le_pow _ _ (Nat.succ_pos _)
              have hc_pos : 1 ≤ cNew := by dsimp only [cNew]; omega
              have hfin : (iterEval body t s j).length ≤
                  polySum M' j s * (cNew * (polySum M' j s + 1) ^ dNew) := by
                calc (iterEval body t s j).length
                    ≤ sccSum (iterEval body t s) := hj_le_scc _
                  _ ≤ sccSum s := hscc_const t
                  _ ≤ polySum M' j s := hscc_s_le
                  _ ≤ polySum M' j s * (1 * 1) := by simp
                  _ ≤ polySum M' j s * (cNew * (polySum M' j s + 1) ^ dNew) :=
                      Nat.mul_le_mul_left _ (Nat.mul_le_mul hc_pos h1pow_d)
              exact Nat.le_trans hfin (Nat.le_add_left _ _)
  obtain ⟨cR, dR, hRankN⟩ := hRank n
  -- Bound `totalStackLen (iterEval body t s)` for `t < (s r).length` to bound `evalStackSteps`
  have hTotalIter : ∃ cT dT : Nat, ∀ (s : StackState n) (t : Nat), t ≤ (s r).length →
      totalStackLen (iterEval body t s) ≤ cT * (totalStackLen s + 1) ^ dT := by
    refine ⟨n * (1 + cR + 1), dR + 1, fun s t ht => ?_⟩
    unfold totalStackLen
    have hle : ∀ j : Fin n, (iterEval body t s j).length ≤
        (1 + cR + 1) * (totalStackLen s + 1) ^ (dR + 1) := by
      intro j
      have hj := hRankN j (reachEqCount_le_n B j) s t ht
      have hL := linSum_le_total M' j s
      have hP := polySum_le_total M' j s
      set T := totalStackLen s
      have hT_le : T ≤ (T + 1) ^ (dR + 1) :=
        Nat.le_trans (Nat.le_succ T) (Nat.le_self_pow (Nat.succ_ne_zero _) (T + 1))
      have hpoly : polySum M' j s * (cR * (polySum M' j s + 1) ^ dR) ≤ cR * (T + 1) ^ (dR + 1) := by
        calc _ ≤ T * (cR * (T + 1) ^ dR) := poly_mono_eval hP
          _ ≤ (T + 1) * (cR * (T + 1) ^ dR) := Nat.mul_le_mul_right _ (Nat.le_succ T)
          _ = cR * (T + 1) ^ (dR + 1) := by rw [Nat.pow_succ]; ac_rfl
      have : (1 + cR + 1) * (T + 1) ^ (dR + 1) =
          1 * (T + 1) ^ (dR + 1) + cR * (T + 1) ^ (dR + 1) + 1 * (T + 1) ^ (dR + 1) := by
        simp only [Nat.add_mul]
      omega
    calc _ ≤ ((List.finRange n).map fun _ =>
            (1 + cR + 1) * (totalStackLen s + 1) ^ (dR + 1)).sum := sum_finRange_map_le _ _ hle
      _ = n * (1 + cR + 1) * (totalStackLen s + 1) ^ (dR + 1) := by
          rw [sum_list_const_eq, List.length_finRange, Nat.mul_assoc]
  obtain ⟨cT, dT, hTI⟩ := hTotalIter
  refine ⟨⟨cR, dR, 0, wb.cStep * (cT + 1) ^ wb.dStep + 1, dT * wb.dStep + 1, fun s j => ?_, fun s => ?_⟩⟩
  · have hres := hRankN j (reachEqCount_le_n B j) s (s r).length le_rfl
    dsimp only [M', df'] at hres
    simpa [evalStackStmt_loop, dfAnalyze, loopDFAnalysis] using
      Nat.le_trans hres (Nat.le_refl _)
  · rw [evalStackSteps_loop]
    set T := totalStackLen s + 1
    have hT : 1 ≤ T := Nat.succ_pos _
    have hiter_steps : ∀ k : Nat, k ≤ (s r).length →
        iterEvalSteps body k s ≤ k * (wb.cStep * (cT + 1) ^ wb.dStep * T ^ (dT * wb.dStep)) := by
      intro k hk
      induction k with
      | zero => simp [iterEvalSteps]
      | succ k ihk =>
          simp only [iterEvalSteps]
          have ihk' := ihk (Nat.le_trans (Nat.le_succ k) hk)
          have hti : totalStackLen (iterEval body k s) + 1 ≤ (cT + 1) * T ^ dT := by
            have htk : totalStackLen (iterEval body k s) ≤ cT * T ^ dT :=
              hTI s k (Nat.le_trans (Nat.le_succ k) hk)
            have h1 : 1 ≤ T ^ dT := Nat.one_le_pow _ _ hT
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hstep_k : evalStackSteps body (iterEval body k s) ≤
              wb.cStep * (cT + 1) ^ wb.dStep * T ^ (dT * wb.dStep) := by
            have hpow : (totalStackLen (iterEval body k s) + 1) ^ wb.dStep ≤
                (cT + 1) ^ wb.dStep * T ^ (dT * wb.dStep) := by
              calc _ ≤ ((cT + 1) * T ^ dT) ^ wb.dStep := Nat.pow_le_pow_left hti _
                _ = (cT + 1) ^ wb.dStep * (T ^ dT) ^ wb.dStep := Nat.mul_pow _ _ _
                _ = (cT + 1) ^ wb.dStep * T ^ (dT * wb.dStep) := by rw [← Nat.pow_mul]
            calc evalStackSteps body (iterEval body k s)
                ≤ wb.cStep * (totalStackLen (iterEval body k s) + 1) ^ wb.dStep := wb.step_le _
              _ ≤ wb.cStep * ((cT + 1) ^ wb.dStep * T ^ (dT * wb.dStep)) :=
                  Nat.mul_le_mul_left _ hpow
              _ = wb.cStep * (cT + 1) ^ wb.dStep * T ^ (dT * wb.dStep) := by rw [Nat.mul_assoc]
          rw [Nat.succ_mul]
          omega
    have hsr : (s r).length ≤ T := Nat.le_trans (len_le_totalStackLen s r) (Nat.le_succ _)
    have h1 : 1 ≤ T ^ (dT * wb.dStep + 1) := Nat.one_le_pow _ _ hT
    calc iterEvalSteps body (s r).length s + 1
        ≤ (s r).length * (wb.cStep * (cT + 1) ^ wb.dStep * T ^ (dT * wb.dStep)) + 1 :=
            Nat.add_le_add_right (hiter_steps (s r).length le_rfl) 1
      _ ≤ T * (wb.cStep * (cT + 1) ^ wb.dStep * T ^ (dT * wb.dStep)) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hsr) 1
      _ = wb.cStep * (cT + 1) ^ wb.dStep * T ^ (dT * wb.dStep + 1) + 1 := by
            rw [Nat.pow_succ, Nat.mul_comm (T ^ (dT * wb.dStep)) T]
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (wb.cStep * (cT + 1) ^ wb.dStep + 1) * T ^ (dT * wb.dStep + 1) := by
            rw [Nat.add_mul, Nat.one_mul]; omega

/-- Main Section 1 invariant: every stack program with `garlandMeasure P = 0` satisfies
`PolyDFSpec P`. -/
theorem muZero_polyDFSpec {n : Nat} (P : StackStmt n) (hmu : garlandMeasure P = 0) :
    PolyDFSpec P := by
  induction P with
  | nop => exact polyDF_nop
  | nil r => exact polyDF_nil r
  | push r b => exact polyDF_push r b
  | pop r => exact polyDF_pop r
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [garlandMeasure, Nat.max_eq_zero_iff] at hmu
      exact polyDF_seq (ih₁ hmu.1) (ih₂ hmu.2)
  | ifTop r pE p₀ p₁ ihE ih₀ ih₁ =>
      simp only [garlandMeasure, Nat.max_eq_zero_iff] at hmu
      exact polyDF_ifTop r (ihE hmu.1) (ih₀ hmu.2.1) (ih₁ hmu.2.2)
  | loop r body ih =>
      simp only [garlandMeasure] at hmu
      by_cases hbc : hasBranchingCycle (dfAnalyze body).mat = true
      · simp [hbc] at hmu
      · have hbcf : hasBranchingCycle (dfAnalyze body).mat = false :=
          Bool.eq_false_iff.mpr hbc
        simp only [hbcf, Bool.false_eq_true, ↓reduceIte] at hmu
        exact polyDF_loop r (ih hmu) hbcf

/-- Every `μ = 0` stack program keeps total stack length polynomially bounded in initial
`totalStackLen s`. -/
theorem muZero_totalStackLen_poly {n : Nat} (P : StackStmt n) (hmu : garlandMeasure P = 0) :
    ∃ c d : Nat, ∀ s : StackState n,
      totalStackLen (evalStackStmt P s) ≤ c * (totalStackLen s + 1) ^ d := by
  obtain ⟨w⟩ := muZero_polyDFSpec P hmu
  exact polyDFWitness_totalStackLen_le w

/-- Every `μ = 0` stack program terminates within polynomially many machine steps in initial
`totalStackLen s`. -/
theorem muZero_steps_poly {n : Nat} (P : StackStmt n) (hmu : garlandMeasure P = 0) :
    ∃ c d : Nat, ∀ s : StackState n,
      evalStackSteps P s ≤ c * (totalStackLen s + 1) ^ d := by
  obtain ⟨w⟩ := muZero_polyDFSpec P hmu
  exact ⟨w.cStep, w.dStep, w.step_le⟩

/-! ## Section 2: Compilation to `SProg` / `BinaryMachine` and `μ = 0` Soundness -/

section StackCompilation

open PNP.BinaryBlock

/-- Embeds a stack-program register index `r : Fin n` into `Fin (n + 4)`. -/
def liftFin {n : Nat} (r : Fin n) : Fin (n + 4) := ⟨r.val, by omega⟩

/-- Auxiliary loop-counter register index `n` in `Fin (n + 4)`. -/
def cntFin (n : Nat) : Fin (n + 4) := ⟨n, by omega⟩

/-- Auxiliary scratch-copy register index `n + 1` in `Fin (n + 4)`. -/
def tmpFin (n : Nat) : Fin (n + 4) := ⟨n + 1, by omega⟩

/-- Auxiliary loop-flag register index `n + 2` in `Fin (n + 4)`. -/
def flgFin (n : Nat) : Fin (n + 4) := ⟨n + 2, by omega⟩

/-- Auxiliary unary-frame stack index `n + 3` in `Fin (n + 4)`. -/
def stkFin (n : Nat) : Fin (n + 4) := ⟨n + 3, by omega⟩

/-- Embeds a `StackState n` together with auxiliary counter `cnt` and loop-frame stack `stk` into
an `SState (n + 4)`. -/
def embedState (n : Nat) (s : StackState n) (cnt stk : Word) : SState (n + 4) :=
  fun i => if h : i.val < n then s ⟨i.val, h⟩
           else if i.val = n then cnt
           else if i.val = n + 3 then stk
           else []

@[simp] private theorem embedState_liftFin {n : Nat} (s : StackState n) (cnt stk : Word)
    (r : Fin n) : embedState n s cnt stk (liftFin r) = s r := by
  simp [embedState, liftFin, r.isLt]

@[simp] private theorem embedState_cntFin {n : Nat} (s : StackState n) (cnt stk : Word) :
    embedState n s cnt stk (cntFin n) = cnt := by
  simp [embedState, cntFin]

@[simp] private theorem embedState_tmpFin {n : Nat} (s : StackState n) (cnt stk : Word) :
    embedState n s cnt stk (tmpFin n) = [] := by
  simp [embedState, tmpFin]

@[simp] private theorem embedState_flgFin {n : Nat} (s : StackState n) (cnt stk : Word) :
    embedState n s cnt stk (flgFin n) = [] := by
  simp [embedState, flgFin]

@[simp] private theorem embedState_stkFin {n : Nat} (s : StackState n) (cnt stk : Word) :
    embedState n s cnt stk (stkFin n) = stk := by
  simp [embedState, stkFin]

@[simp] private theorem supd_self {k : Nat} (s : SState k) (j : Fin k) (v : Word) :
    supd s j v j = v := by simp [supd]

private theorem supd_ne {k : Nat} (s : SState k) {i j : Fin k} (h : i ≠ j)
    (v : Word) : supd s j v i = s i := by simp [supd, h]

private theorem supd_same {k : Nat} (s : SState k) (j : Fin k) (v1 v2 : Word) :
    supd (supd s j v1) j v2 = supd s j v2 := by
  funext i; by_cases h : i = j <;> simp [supd, h]

private theorem supd_comm {k : Nat} (s : SState k) {j1 j2 : Fin k} (hne : j1 ≠ j2)
    (v1 v2 : Word) : supd (supd s j1 v1) j2 v2 = supd (supd s j2 v2) j1 v1 := by
  funext i; unfold supd
  by_cases h1 : i = j1 <;> by_cases h2 : i = j2
  · exact absurd (h1.symm.trans h2) hne
  · subst h1; simp [hne]
  · subst h2; simp [hne.symm]
  · simp [h1, h2]

private theorem finRange_succ_last_eq (k : Nat) :
    List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  apply Fin.ext
  simp only [List.getElem_finRange]
  by_cases hi : i < k
  · simp [List.getElem_append_left, hi]
  · have heq : i = k := by simp at h1; omega
    subst heq
    simp [List.getElem_append_right]

private theorem finRange_sum_succ_last (k : Nat) (f : Fin (k + 1) → Nat) :
    ((List.finRange (k + 1)).map f).sum =
      ((List.finRange k).map fun i => f i.castSucc).sum + f (Fin.last k) := by
  rw [finRange_succ_last_eq, List.map_append, List.sum_append, List.map_map,
    List.map_singleton, List.sum_singleton]
  rfl

/-- Total stack length of `embedState n s cnt stk` equals `totalStackLen s + cnt.length + stk.length`. -/
theorem totalLen_embedState (n : Nat) (s : StackState n) (cnt stk : Word) :
    totalLen (embedState n s cnt stk) = totalStackLen s + cnt.length + stk.length := by
  unfold totalLen totalStackLen stoList
  rw [List.map_map]
  change ((List.finRange (n + 4)).map fun i => (embedState n s cnt stk i).length).sum =
    ((List.finRange n).map fun i => (s i).length).sum + cnt.length + stk.length
  rw [finRange_sum_succ_last, finRange_sum_succ_last, finRange_sum_succ_last, finRange_sum_succ_last]
  have hf : ((List.finRange n).map fun i =>
      (embedState n s cnt stk i.castSucc.castSucc.castSucc.castSucc).length) =
      (List.finRange n).map fun i => (s i).length :=
    List.map_congr_left fun i _ => by simp [embedState, i.isLt]
  rw [hf]
  simp [embedState, Fin.val_last, Fin.val_castSucc]

private theorem supd_embed_reg {n : Nat} (s : StackState n) (r : Fin n) (w cnt stk : Word) :
    supd (embedState n s cnt stk) (liftFin r) w = embedState n (updateStack s r w) cnt stk := by
  funext i; unfold supd embedState liftFin updateStack
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceDIte]
    by_cases he : i.val = r.val
    · have h1 : i = ⟨r.val, by omega⟩ := Fin.ext he
      simp [h1]
    · have h1 : i ≠ ⟨r.val, by omega⟩ := fun h => he (congrArg Fin.val h)
      have h2 : (⟨i.val, hi⟩ : Fin n) ≠ r := fun h => he (congrArg Fin.val h)
      simp [h1, h2]
  · have h1 : i ≠ ⟨r.val, by omega⟩ := fun h => hi (by rw [h]; exact r.isLt)
    simp [hi, h1]

private theorem supd_embed_cnt {n : Nat} (s : StackState n) (cnt cnt' stk : Word) :
    supd (embedState n s cnt stk) (cntFin n) cnt' = embedState n s cnt' stk := by
  funext i; unfold supd embedState cntFin
  by_cases hi : i = ⟨n, by omega⟩
  · subst hi; simp
  · have hv : i.val ≠ n := fun h => hi (Fin.ext h)
    simp [hi, hv]

private theorem supd_embed_stk {n : Nat} (s : StackState n) (cnt stk stk' : Word) :
    supd (embedState n s cnt stk) (stkFin n) stk' = embedState n s cnt stk' := by
  funext i; unfold supd embedState stkFin
  by_cases hi : i = ⟨n + 3, by omega⟩
  · subst hi; simp
  · have hv : i.val ≠ n + 3 := fun h => hi (Fin.ext h)
    simp [hi, hv]

/-- Resource-bounded `SProg` execution predicate: `P` maps `s` to `s'` in `≤ T` steps and `≤ M`
total stack length. -/
def sRun {k : Nat} (P : SProg k) (s s' : SState k) (T M : Nat) : Prop :=
  ∃ t m, t ≤ T ∧ m ≤ M ∧ SRuns P s t m s'

/-- Monotonicity of `sRun` in its step and memory bounds. -/
theorem sRun_mono {k : Nat} {P : SProg k} {s s' : SState k} {T T' M M' : Nat}
    (h : sRun P s s' T M) (hT : T ≤ T') (hM : M ≤ M') : sRun P s s' T' M' :=
  let ⟨t, m, ht, hm, hr⟩ := h; ⟨t, m, le_trans ht hT, le_trans hm hM, hr⟩

/-- Sequential composition of `sRun` witnesses. -/
theorem sRun_seq {k : Nat} {p1 p2 : SProg k} {s s1 s2 : SState k} {T1 T2 M1 M2 : Nat}
    (h1 : sRun p1 s s1 T1 M1) (h2 : sRun p2 s1 s2 T2 M2) :
    sRun (.seq p1 p2) s s2 (T1 + T2) (max M1 M2) :=
  let ⟨t1, m1, ht1, hm1, hr1⟩ := h1; let ⟨t2, m2, ht2, hm2, hr2⟩ := h2
  ⟨t1 + t2, max m1 m2, Nat.add_le_add ht1 ht2, max_le_max hm1 hm2, SRuns.seq hr1 hr2⟩

private theorem clearS_run {k : Nat} (j : Fin k) (s : SState k) :
    sRun (.whilePop j .nop .nop) s (supd s j []) ((s j).length + 1) (totalLen s) := by
  have hgen : ∀ (w : Word) (st : SState k), st j = w →
      sRun (.whilePop j .nop .nop) st (supd st j []) (w.length + 1) (totalLen st) := by
    intro w
    induction w with
    | nil =>
        intro st hst
        have hself : supd st j [] = st := by
          funext i; unfold supd; split_ifs with hi <;> simp [hi, hst]
        rw [hself]
        exact ⟨1, totalLen st, le_rfl, le_rfl, SRuns.whileNil hst⟩
    | cons b bs ih =>
        intro st hst
        have hbody : sRun (if b then .nop else .nop) (supd st j bs) (supd st j bs)
            0 (totalLen (supd st j bs)) :=
          ⟨0, totalLen (supd st j bs), le_rfl, le_rfl, by cases b <;> exact SRuns.nop _⟩
        have ih' := ih (supd st j bs) (supd_self st j bs)
        rw [supd_same] at ih'
        have hlen : totalLen (supd st j bs) ≤ totalLen st := by
          have := totalLen_supd st j bs; rw [hst, List.length_cons] at this; omega
        obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hbody
        obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih'
        refine ⟨t1 + t2 + 1, max (totalLen st) (max m1 m2), by simp; omega, by omega,
          SRuns.whileCons hst hr1 hr2⟩
  exact hgen (s j) s rfl

private theorem revMoveS_run {k : Nat} {src dst : Fin k} (hne : src ≠ dst) :
    ∀ (w : Word) (s : SState k), s src = w →
      sRun (.whilePop src (.push dst false) (.push dst true)) s
        (supd (supd s dst (w.reverse ++ s dst)) src []) (2 * w.length + 1) (totalLen s + w.length)
  | [], s, h => by
      have hself : supd (supd s dst (([] : Word).reverse ++ s dst)) src [] = s := by
        funext i; by_cases hi : i = src <;> by_cases hd : i = dst <;> simp_all [supd]
      rw [hself]
      exact ⟨1, totalLen s, by simp, Nat.le_add_right _ _, SRuns.whileNil h⟩
  | b :: bs, s, h => by
      let s1 := supd s src bs
      let s2 := supd s1 dst (b :: s1 dst)
      have hb : sRun (if b then .push dst true else .push dst false) s1 s2 1 (totalLen s1 + 1) :=
        ⟨1, totalLen s1 + 1, le_rfl, le_rfl, by cases b <;> exact SRuns.push dst _ s1⟩
      have hs2_src : s2 src = bs := by dsimp only [s2, s1]; rw [supd_ne _ hne, supd_self]
      have ih := revMoveS_run hne bs s2 hs2_src
      have hfin : supd (supd s2 dst (bs.reverse ++ s2 dst)) src [] =
          supd (supd s dst ((b :: bs).reverse ++ s dst)) src [] := by
        have hs1d : s1 dst = s dst := supd_ne s hne.symm bs
        have hs2d : s2 dst = b :: s dst := by simp [s2, hs1d]
        rw [supd_same, hs2d]
        dsimp only [s1]
        rw [supd_comm s hne, supd_same]
        simp [List.reverse_cons, List.append_assoc]
      rw [hfin] at ih
      have hl1 : totalLen s1 + 1 = totalLen s := by
        have hm := totalLen_supd s src bs; rw [h, List.length_cons] at hm
        change totalLen s1 + _ = _ at hm; omega
      have hl2 : totalLen s2 = totalLen s := by
        have hm := totalLen_supd s1 dst (b :: s1 dst); rw [List.length_cons] at hm
        change totalLen s2 + _ = _ at hm; omega
      rw [hl2] at ih
      obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hb; obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih
      rw [List.length_cons]
      exact ⟨t1 + t2 + 1, max (totalLen s) (max m1 m2), by omega, by omega,
        SRuns.whileCons h hr1 hr2⟩

private theorem moveTrueS_run {k : Nat} {src dst : Fin k} (hne : src ≠ dst) :
    ∀ (m : Nat) (s : SState k), s src = List.replicate m true →
      sRun (.whilePop src (.push dst true) (.push dst true)) s
        (supd (supd s dst (List.replicate m true ++ s dst)) src [])
        (2 * m + 1) (totalLen s + m)
  | 0, s, h => by
      have hself : supd (supd s dst (List.replicate 0 true ++ s dst)) src [] = s := by
        funext i; by_cases hi : i = src <;> by_cases hd : i = dst <;> simp_all [supd]
      rw [hself]
      exact ⟨1, totalLen s, by simp, Nat.le_add_right _ _, SRuns.whileNil h⟩
  | m + 1, s, h => by
      let s1 := supd s src (List.replicate m true)
      let s2 := supd s1 dst (true :: s1 dst)
      have hb : sRun (if true then .push dst true else .push dst true) s1 s2 1 (totalLen s1 + 1) :=
        ⟨1, totalLen s1 + 1, le_rfl, le_rfl, SRuns.push dst true s1⟩
      have hs2_src : s2 src = List.replicate m true := by
        dsimp only [s2, s1]; rw [supd_ne _ hne, supd_self]
      have ih := moveTrueS_run hne m s2 hs2_src
      have hfin : supd (supd s2 dst (List.replicate m true ++ s2 dst)) src [] =
          supd (supd s dst (List.replicate (m + 1) true ++ s dst)) src [] := by
        have hs1d : s1 dst = s dst := supd_ne s hne.symm (List.replicate m true)
        have hs2d : s2 dst = true :: s dst := by simp [s2, hs1d]
        rw [supd_same, hs2d]
        dsimp only [s1]
        rw [supd_comm s hne, supd_same]
        simp [List.replicate_succ', List.append_assoc]
      rw [hfin] at ih
      have hl1 : totalLen s1 + 1 = totalLen s := by
        have hm := totalLen_supd s src (List.replicate m true)
        rw [h, List.length_replicate, List.length_replicate] at hm
        change totalLen s1 + _ = _ at hm; omega
      have hl2 : totalLen s2 = totalLen s := by
        have hm := totalLen_supd s1 dst (true :: s1 dst); rw [List.length_cons] at hm
        change totalLen s2 + _ = _ at hm; omega
      rw [hl2] at ih
      obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hb; obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih
      exact ⟨t1 + t2 + 1, max (totalLen s) (max m1 m2), by omega, by omega,
        SRuns.whileCons h hr1 hr2⟩

private theorem copyLenS_run {n : Nat} (r : Fin n) (s : StackState n) (stk : Word) :
    let copyLen := SProg.seq
      (.whilePop (liftFin r)
        (.seq (.push (tmpFin n) false) (.push (cntFin n) true))
        (.seq (.push (tmpFin n) true) (.push (cntFin n) true)))
      (.whilePop (tmpFin n) (.push (liftFin r) false) (.push (liftFin r) true))
    sRun copyLen (embedState n s [] stk)
      (embedState n s (List.replicate (s r).length true) stk)
      (5 * (s r).length + 2) (totalStackLen s + 2 * (s r).length + stk.length) := by
  intro copyLen
  let step1 := SProg.whilePop (liftFin r)
    (.seq (.push (tmpFin n) false) (.push (cntFin n) true))
    (.seq (.push (tmpFin n) true) (.push (cntFin n) true))
  have hrc : liftFin r ≠ cntFin n := by simp [liftFin, cntFin, Fin.ext_iff]; omega
  have hrt' : liftFin r ≠ tmpFin n := by simp [liftFin, tmpFin, Fin.ext_iff]; omega
  have htc : tmpFin n ≠ cntFin n := by simp [tmpFin, cntFin, Fin.ext_iff]
  have hgen1 : ∀ (w : Word) (st : SState (n + 4)), st (liftFin r) = w →
      sRun step1 st
        (supd (supd (supd st (tmpFin n) (w.reverse ++ st (tmpFin n)))
          (cntFin n) (List.replicate w.length true ++ st (cntFin n))) (liftFin r) [])
        (3 * w.length + 1) (totalLen st + w.length) := by
    intro w
    induction w with
    | nil =>
        intro st hst
        have hself : supd (supd (supd st (tmpFin n) (([] : Word).reverse ++ st (tmpFin n)))
            (cntFin n) (List.replicate ([] : Word).length true ++ st (cntFin n))) (liftFin r) [] = st := by
          funext i
          by_cases h1 : i = liftFin r <;> by_cases h2 : i = cntFin n <;>
            by_cases h3 : i = tmpFin n <;> simp_all [supd]
        rw [hself]
        exact ⟨1, totalLen st, by simp, Nat.le_add_right _ _, SRuns.whileNil hst⟩
    | cons b bs ih =>
        intro st hst
        let st1 := supd st (liftFin r) bs
        let st2 := supd st1 (tmpFin n) (b :: st1 (tmpFin n))
        let st3 := supd st2 (cntFin n) (true :: st2 (cntFin n))
        have hb : sRun (if b then .seq (.push (tmpFin n) true) (.push (cntFin n) true)
            else .seq (.push (tmpFin n) false) (.push (cntFin n) true)) st1 st3 2 (totalLen st1 + 2) := by
          have hs1 : sRun (.push (tmpFin n) b) st1 st2 1 (totalLen st1 + 1) :=
            ⟨1, totalLen st1 + 1, le_rfl, le_rfl, SRuns.push _ _ _⟩
          have hs2 : sRun (.push (cntFin n) true) st2 st3 1 (totalLen st2 + 1) :=
            ⟨1, totalLen st2 + 1, le_rfl, le_rfl, SRuns.push _ _ _⟩
          have hl2 : totalLen st2 = totalLen st1 + 1 := by
            have hm := totalLen_supd st1 (tmpFin n) (b :: st1 (tmpFin n))
            rw [List.length_cons] at hm; change totalLen st2 + _ = _ at hm; omega
          have hseq := sRun_seq hs1 hs2
          rw [hl2] at hseq
          cases b <;> exact sRun_mono hseq (by omega) (by omega)
        have hrt : st3 (liftFin r) = bs := by
          dsimp only [st3, st2, st1]
          rw [supd_ne _ hrc, supd_ne _ hrt', supd_self]
        have ih' := ih st3 hrt
        have hfin : supd (supd (supd st3 (tmpFin n) (bs.reverse ++ st3 (tmpFin n)))
            (cntFin n) (List.replicate bs.length true ++ st3 (cntFin n))) (liftFin r) [] =
            supd (supd (supd st (tmpFin n) ((b :: bs).reverse ++ st (tmpFin n)))
              (cntFin n) (List.replicate (b :: bs).length true ++ st (cntFin n))) (liftFin r) [] := by
          have hs_t : st3 (tmpFin n) = b :: st (tmpFin n) := by
            dsimp only [st3, st2, st1]
            rw [supd_ne _ htc, supd_self, supd_ne _ hrt'.symm]
          have hs_c : st3 (cntFin n) = true :: st (cntFin n) := by
            dsimp only [st3, st2, st1]
            rw [supd_self, supd_ne _ htc.symm, supd_ne _ hrc.symm]
          rw [hs_t, hs_c]
          funext i
          by_cases h1 : i = liftFin r
          · subst h1; simp [supd]
          · by_cases h2 : i = cntFin n
            · subst h2; simp [supd, h1, List.replicate_succ', List.append_assoc]
            · by_cases h3 : i = tmpFin n
              · subst h3; simp [supd, h1, h2, List.reverse_cons, List.append_assoc]
              · simp [supd, st3, st2, st1, h1, h2, h3]
        rw [hfin] at ih'
        have hl1 : totalLen st1 + 1 = totalLen st := by
          have hm := totalLen_supd st (liftFin r) bs; rw [hst, List.length_cons] at hm
          change totalLen st1 + _ = _ at hm; omega
        have hl3 : totalLen st3 = totalLen st + 1 := by
          have ha := totalLen_supd st1 (tmpFin n) (b :: st1 (tmpFin n))
          have hc := totalLen_supd st2 (cntFin n) (true :: st2 (cntFin n))
          rw [List.length_cons] at ha hc
          change totalLen st2 + _ = _ at ha
          change totalLen st3 + _ = _ at hc
          omega
        rw [hl3] at ih'
        obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hb; obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih'
        rw [List.length_cons]
        exact ⟨t1 + t2 + 1, max (totalLen st) (max m1 m2), by omega, by omega,
          SRuns.whileCons hst hr1 hr2⟩
  have h1 := hgen1 (s r) (embedState n s [] stk) (embedState_liftFin s [] stk r)
  have htl0 : totalLen (embedState n s [] stk) = totalStackLen s + stk.length := by
    rw [totalLen_embedState]; simp
  rw [htl0] at h1
  set stA := supd (supd (supd (embedState n s [] stk) (tmpFin n)
    ((s r).reverse ++ embedState n s [] stk (tmpFin n)))
    (cntFin n) (List.replicate (s r).length true ++ embedState n s [] stk (cntFin n))) (liftFin r) []
  have htmpA : stA (tmpFin n) = (s r).reverse := by
    dsimp only [stA]
    rw [supd_ne _ hrt'.symm, supd_ne _ htc, supd_self, embedState_tmpFin, List.append_nil]
  have h2 := revMoveS_run hrt'.symm (s r).reverse stA htmpA
  have hsw : stA = supd (embedState n (updateStack s r []) (List.replicate (s r).length true) stk)
      (tmpFin n) (s r).reverse := by
    funext i
    by_cases h1i : i = liftFin r
    · subst h1i
      dsimp only [stA]
      rw [supd_self, supd_ne _ hrt', embedState_liftFin, updateStack]
      simp
    · by_cases h2i : i = tmpFin n
      · subst h2i; rw [htmpA, supd_self]
      · by_cases h3i : i = cntFin n
        · subst h3i
          dsimp only [stA]
          rw [supd_ne _ hrc.symm, supd_self, embedState_cntFin, List.append_nil,
            supd_ne _ htc.symm, embedState_cntFin]
        · dsimp only [stA]
          rw [supd_ne _ h1i, supd_ne _ h3i, supd_ne _ h2i, supd_ne _ h2i]
          by_cases hi : i.val < n
          · have hne : (⟨i.val, hi⟩ : Fin n) ≠ r := fun h => h1i (Fin.ext (congrArg (@Fin.val n) h))
            simp [embedState, hi, updateStack, hne]
          · have hni : i.val ≠ n := fun h => h3i (Fin.ext h)
            simp [embedState, hi, hni]
  have htlA : totalLen stA = totalStackLen s + (s r).length + stk.length := by
    have hm := totalLen_supd (embedState n (updateStack s r []) (List.replicate (s r).length true) stk)
      (tmpFin n) (s r).reverse
    rw [← hsw] at hm
    have hsum : totalLen (embedState n (updateStack s r []) (List.replicate (s r).length true) stk) =
        totalStackLen (updateStack s r []) + (s r).length + stk.length := by
      rw [totalLen_embedState, List.length_replicate]
    rw [embedState_tmpFin, List.length_nil, Nat.add_zero, List.length_reverse, hsum] at hm
    have hupd := totalStackLen_updateStack s r []
    rw [List.length_nil] at hupd
    omega
  rw [htlA, List.length_reverse] at h2
  have hfin : supd (supd stA (liftFin r) ((s r).reverse.reverse ++ stA (liftFin r))) (tmpFin n) [] =
      embedState n s (List.replicate (s r).length true) stk := by
    rw [hsw]
    have hsl : supd (embedState n (updateStack s r []) (List.replicate (s r).length true) stk)
        (tmpFin n) (s r).reverse (liftFin r) = [] := by
      rw [supd_ne _ hrt', embedState_liftFin, updateStack]
      simp
    rw [hsl, List.reverse_reverse, List.append_nil, supd_comm _ hrt'.symm, supd_same]
    have hback : supd (embedState n (updateStack s r []) (List.replicate (s r).length true) stk)
        (liftFin r) (s r) = embedState n s (List.replicate (s r).length true) stk := by
      rw [supd_embed_reg]
      congr 1
      funext j; unfold updateStack; split_ifs with h <;> simp [h]
    rw [hback]
    funext i; by_cases hi : i = tmpFin n
    · subst hi; simp [embedState_tmpFin]
    · rw [supd_ne _ hi]
  rw [hfin] at h2
  exact sRun_mono (sRun_seq h1 h2) (by omega) (by omega)

private theorem restoreCntS_run {n : Nat} :
    ∀ (k : Nat) (s : StackState n) (stk : Word),
      let restoreCnt := SProg.seq (.push (flgFin n) true)
        (.whilePop (flgFin n) .nop
          (.pop (stkFin n) .nop .nop (.seq (.push (cntFin n) true) (.push (flgFin n) true))))
      sRun restoreCnt (embedState n s [] (List.replicate k true ++ false :: stk))
        (embedState n s (List.replicate k true) stk)
        (4 * k + 4) (totalStackLen s + k + stk.length + 2) := by
  intro k s stk restoreCnt
  let body := SProg.pop (stkFin n) .nop .nop (.seq (.push (cntFin n) true) (.push (flgFin n) true))
  have hfc : flgFin n ≠ cntFin n := by simp [flgFin, cntFin, Fin.ext_iff]
  have hfs : flgFin n ≠ stkFin n := by simp [flgFin, stkFin, Fin.ext_iff]
  have hcs : cntFin n ≠ stkFin n := by simp [cntFin, stkFin, Fin.ext_iff]
  have hloop : ∀ (m c : Nat),
      let st0 : SState (n + 4) := fun i =>
        if i = flgFin n then [true]
        else if i = cntFin n then List.replicate c true
        else if i = stkFin n then List.replicate m true ++ false :: stk
        else embedState n s [] [] i
      sRun (.whilePop (flgFin n) .nop body) st0
        (embedState n s (List.replicate (c + m) true) stk)
        (4 * m + 3) (totalStackLen s + c + m + stk.length + 2) := by
    intro m
    induction m with
    | zero =>
        intro c st0
        let st1 : SState (n + 4) := supd st0 (flgFin n) []
        have htop : st1 (stkFin n) = false :: stk := by
          dsimp only [st1]; rw [supd_ne _ hfs.symm]
          simp [st0, hfs.symm, hcs.symm]
        have hclr : supd st1 (stkFin n) stk = embedState n s (List.replicate c true) stk := by
          funext i
          by_cases h1 : i = stkFin n
          · subst h1; simp
          · by_cases h2 : i = flgFin n
            · subst h2; dsimp only [st1]; rw [supd_ne _ hfs]; simp [supd]
            · by_cases h3 : i = cntFin n
              · subst h3; rw [supd_ne _ hcs]; dsimp only [st1]
                rw [supd_ne _ hfc.symm]; simp [st0, hfc.symm]
              · rw [supd_ne _ h1]; simp only [st1]; rw [supd_ne _ h2]
                simp [st0, h1, h2, h3, embedState, show i.val ≠ n from fun h => h3 (Fin.ext h),
                  show i.val ≠ n + 3 from fun h => h1 (Fin.ext h)]
        have hpop : sRun body st1 (embedState n s (List.replicate c true) stk) 1 (totalLen st1) := by
          have hn : sRun .nop (supd st1 (stkFin n) stk) (embedState n s (List.replicate c true) stk)
              0 (totalLen (embedState n s (List.replicate c true) stk)) := by
            rw [hclr]; exact ⟨0, _, le_rfl, le_rfl, SRuns.nop _⟩
          have hln : totalLen (embedState n s (List.replicate c true) stk) ≤ totalLen st1 := by
            rw [totalLen_embedState, List.length_replicate]
            have hm := totalLen_supd st1 (stkFin n) stk
            rw [hclr, totalLen_embedState, List.length_replicate, htop, List.length_cons] at hm
            omega
          obtain ⟨tn, mn, htn, hmn, hrn⟩ := hn
          refine ⟨tn + 1, max (totalLen st1) mn, by omega, by omega,
            SRuns.popCons (b := false) htop hrn⟩
        have hnil : sRun (.whilePop (flgFin n) .nop body)
            (embedState n s (List.replicate c true) stk)
            (embedState n s (List.replicate c true) stk) 1
            (totalLen (embedState n s (List.replicate c true) stk)) :=
          ⟨1, _, le_rfl, le_rfl, SRuns.whileNil (embedState_flgFin _ _ _)⟩
        have hflg : st0 (flgFin n) = [true] := by simp [st0]
        have htl_1 : totalLen st1 = totalStackLen s + c + stk.length + 1 := by
          have hm := totalLen_supd st1 (stkFin n) stk
          rw [hclr, totalLen_embedState, List.length_replicate, htop, List.length_cons] at hm
          omega
        have htl_0 : totalLen st0 = totalStackLen s + c + stk.length + 2 := by
          have hm := totalLen_supd st0 (flgFin n) []
          change totalLen st1 + (st0 (flgFin n)).length = totalLen st0 + [].length at hm
          rw [hflg, List.length_singleton, List.length_nil, htl_1] at hm; omega
        obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hpop
        obtain ⟨t2, m2, ht2, hm2, hr2⟩ := hnil
        simpa [Nat.add_zero] using show sRun (.whilePop (flgFin n) .nop body) st0
            (embedState n s (List.replicate c true) stk) 3 (totalStackLen s + c + stk.length + 2) from
          ⟨t1 + t2 + 1, max (totalLen st0) (max m1 m2), by omega, by
            rw [totalLen_embedState, List.length_replicate] at hm2; omega,
            SRuns.whileCons (b := true) hflg hr1 hr2⟩
    | succ m ih =>
        intro c st0
        let st1 : SState (n + 4) := supd st0 (flgFin n) []
        let st2 : SState (n + 4) := supd st1 (stkFin n) (List.replicate m true ++ false :: stk)
        let st3 : SState (n + 4) := supd st2 (cntFin n) (true :: st2 (cntFin n))
        let st4 : SState (n + 4) := supd st3 (flgFin n) [true]
        have htop : st1 (stkFin n) = true :: (List.replicate m true ++ false :: stk) := by
          dsimp only [st1]; rw [supd_ne _ hfs.symm]
          simp [st0, hfs.symm, hcs.symm, List.replicate_succ]
        have hseq_b : sRun (.seq (.push (cntFin n) true) (.push (flgFin n) true))
            st2 st4 2 (totalLen st2 + 2) := by
          have ha : sRun (.push (cntFin n) true) st2 st3 1 (totalLen st2 + 1) :=
            ⟨1, _, le_rfl, le_rfl, SRuns.push _ _ _⟩
          have hb' : sRun (.push (flgFin n) true) st3 st4 1 (totalLen st3 + 1) := by
            have he : st3 (flgFin n) = [] := by
              dsimp only [st3, st2, st1]; rw [supd_ne _ hfc, supd_ne _ hfs, supd_self]
            simpa [st4, he] using show sRun (.push (flgFin n) true) st3
              (supd st3 (flgFin n) (true :: st3 (flgFin n))) 1 _ from ⟨1, _, le_rfl, le_rfl, SRuns.push _ _ _⟩
          have hl3 : totalLen st3 = totalLen st2 + 1 := by
            have hm := totalLen_supd st2 (cntFin n) (true :: st2 (cntFin n))
            rw [List.length_cons] at hm; change totalLen st3 + _ = _ at hm; omega
          have hsq := sRun_seq ha hb'
          rw [hl3] at hsq
          exact sRun_mono hsq (by omega) (by omega)
        have ih' := ih (c + 1)
        have hst4_eq : st4 = fun i =>
            if i = flgFin n then [true]
            else if i = cntFin n then List.replicate (c + 1) true
            else if i = stkFin n then List.replicate m true ++ false :: stk
            else embedState n s [] [] i := by
          funext i
          by_cases h1 : i = flgFin n
          · subst h1; simp [st4]
          · by_cases h2 : i = cntFin n
            · subst h2; dsimp only [st4, st3, st2, st1]
              rw [supd_ne _ hfc.symm, supd_self, supd_ne _ hcs, supd_ne _ hfc.symm]
              simp [st0, hfc.symm, List.replicate_succ]
            · by_cases h3 : i = stkFin n
              · subst h3; dsimp only [st4, st3, st2]
                rw [supd_ne _ hfs.symm, supd_ne _ hcs.symm, supd_self]
                simp [h1, h2]
              · dsimp only [st4, st3, st2, st1]
                rw [supd_ne _ h1, supd_ne _ h2, supd_ne _ h3, supd_ne _ h1]
                simp [st0, h1, h2, h3]
        rw [← hst4_eq] at ih'
        have htl2 : totalLen st2 = totalStackLen s + c + m + stk.length + 1 := by
          have hm1 : st2 = embedState n s (List.replicate c true) (List.replicate m true ++ false :: stk) := by
            funext i
            by_cases h1 : i = stkFin n
            · subst h1; simp [st2]
            · by_cases h2 : i = flgFin n
              · subst h2; dsimp only [st2, st1]; rw [supd_ne _ hfs]; simp [supd]
              · by_cases h3 : i = cntFin n
                · subst h3; dsimp only [st2, st1]
                  rw [supd_ne _ hcs, supd_ne _ hfc.symm]
                  simp [st0, hfc.symm]
                · dsimp only [st2, st1]; rw [supd_ne _ h1, supd_ne _ h2]
                  simp [st0, h1, h2, h3, embedState, show i.val ≠ n from fun h => h3 (Fin.ext h),
                    show i.val ≠ n + 3 from fun h => h1 (Fin.ext h)]
          rw [hm1, totalLen_embedState, List.length_replicate, List.length_append,
            List.length_replicate, List.length_cons]
          omega
        have hflg0 : st0 (flgFin n) = [true] := by simp [st0]
        have htl1 : totalLen st1 = totalStackLen s + c + (m + 1) + stk.length + 1 := by
          have hm2 := totalLen_supd st1 (stkFin n) (List.replicate m true ++ false :: stk)
          rw [htop] at hm2
          simp only [List.length_cons, List.length_append, List.length_replicate] at hm2
          change totalLen st2 + _ = _ at hm2
          omega
        have htl0 : totalLen st0 = totalStackLen s + c + (m + 1) + stk.length + 2 := by
          have hm1 := totalLen_supd st0 (flgFin n) []
          change totalLen st1 + (st0 (flgFin n)).length = totalLen st0 + [].length at hm1
          rw [hflg0, List.length_singleton, List.length_nil] at hm1
          omega
        obtain ⟨tb, mb, htb, hmb, hrb⟩ := hseq_b
        obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih'
        have hrew : c + 1 + m = c + (m + 1) := by omega
        rw [hrew] at hr2
        refine ⟨(tb + 1) + t2 + 1, max (totalLen st0) (max (max (totalLen st1) mb) m2),
          by omega, by omega,
          SRuns.whileCons (b := true) hflg0 (SRuns.popCons (b := true) htop hrb) hr2⟩
  have hp1 : sRun (.push (flgFin n) true)
      (embedState n s [] (List.replicate k true ++ false :: stk))
      (supd (embedState n s [] (List.replicate k true ++ false :: stk)) (flgFin n) [true])
      1 (totalStackLen s + k + stk.length + 2) := by
    have hf : embedState n s [] (List.replicate k true ++ false :: stk) (flgFin n) = [] :=
      embedState_flgFin _ _ _
    have htl : totalLen (embedState n s [] (List.replicate k true ++ false :: stk)) =
        totalStackLen s + k + stk.length + 1 := by
      rw [totalLen_embedState, List.length_nil, List.length_append, List.length_replicate,
        List.length_cons]; omega
    simpa [hf, htl] using show sRun (.push (flgFin n) true)
        (embedState n s [] (List.replicate k true ++ false :: stk))
        (supd _ (flgFin n) (true :: _)) 1 _ from ⟨1, _, le_rfl, le_rfl, SRuns.push _ _ _⟩
  have hl_eq : supd (embedState n s [] (List.replicate k true ++ false :: stk)) (flgFin n) [true] =
      fun i => if i = flgFin n then [true]
               else if i = cntFin n then List.replicate 0 true
               else if i = stkFin n then List.replicate k true ++ false :: stk
               else embedState n s [] [] i := by
    funext i
    by_cases h1 : i = flgFin n
    · subst h1; simp
    · by_cases h2 : i = cntFin n
      · subst h2; rw [supd_ne _ hfc.symm, embedState_cntFin]; simp [h1]
      · by_cases h3 : i = stkFin n
        · subst h3; rw [supd_ne _ hfs.symm, embedState_stkFin]; simp [h1, h2]
        · rw [supd_ne _ h1]; simp [h1, h2, h3, embedState,
            show i.val ≠ n + 3 from fun h => h3 (Fin.ext h)]
  have h2 := hloop k 0
  rw [Nat.zero_add] at h2
  rw [← hl_eq] at h2
  exact sRun_mono (sRun_seq hp1 h2) (by omega) (by omega)

/-- Structural compiler from arbitrary `StackStmt n` to `SProg (n + 4)` using unary counter stack
`stkFin n` and auxiliary registers `cntFin n`, `tmpFin n`, `flgFin n`. -/
def stackToSProg {n : Nat} : StackStmt n → SProg (n + 4)
  | .nop => .nop
  | .nil r => .whilePop (liftFin r) .nop .nop
  | .push r b => .push (liftFin r) b
  | .pop r => .pop (liftFin r) .nop .nop .nop
  | .seq p₁ p₂ => .seq (stackToSProg p₁) (stackToSProg p₂)
  | .ifTop r pE p₀ p₁ =>
      .pop (liftFin r) (stackToSProg pE)
        (.seq (.push (liftFin r) false) (stackToSProg p₀))
        (.seq (.push (liftFin r) true) (stackToSProg p₁))
  | .loop r body =>
      let copyLen := SProg.seq
        (.whilePop (liftFin r)
          (.seq (.push (tmpFin n) false) (.push (cntFin n) true))
          (.seq (.push (tmpFin n) true) (.push (cntFin n) true)))
        (.whilePop (tmpFin n) (.push (liftFin r) false) (.push (liftFin r) true))
      let restoreCnt := SProg.seq (.push (flgFin n) true)
        (.whilePop (flgFin n) .nop
          (.pop (stkFin n) .nop .nop (.seq (.push (cntFin n) true) (.push (flgFin n) true))))
      let iterStep := SProg.seq (.push (stkFin n) false)
        (.seq (.whilePop (cntFin n) (.push (stkFin n) true) (.push (stkFin n) true))
          (.seq (stackToSProg body) restoreCnt))
      .seq copyLen (.whilePop (cntFin n) iterStep iterStep)

private theorem evalStackSteps_ifTop_nil {n : Nat} (r : Fin n) (pE p₀ p₁ : StackStmt n)
    {s : StackState n} (h : s r = []) :
    evalStackSteps (.ifTop r pE p₀ p₁) s = evalStackSteps pE s + 1 := by
  simp [evalStackSteps, evalStackWithSteps, h]

private theorem evalStackSteps_ifTop_false {n : Nat} (r : Fin n) (pE p₀ p₁ : StackStmt n)
    {s : StackState n} {bs : Word} (h : s r = false :: bs) :
    evalStackSteps (.ifTop r pE p₀ p₁) s = evalStackSteps p₀ s + 1 := by
  simp [evalStackSteps, evalStackWithSteps, h]

private theorem evalStackSteps_ifTop_true {n : Nat} (r : Fin n) (pE p₀ p₁ : StackStmt n)
    {s : StackState n} {bs : Word} (h : s r = true :: bs) :
    evalStackSteps (.ifTop r pE p₀ p₁) s = evalStackSteps p₁ s + 1 := by
  simp [evalStackSteps, evalStackWithSteps, h]

/-- Total stack length after executing any `StackStmt` is bounded by `totalStackLen s + evalStackSteps P s`. -/
theorem totalStackLen_eval_le {n : Nat} (P : StackStmt n) (s : StackState n) :
    totalStackLen (evalStackStmt P s) ≤ totalStackLen s + evalStackSteps P s := by
  induction P generalizing s with
  | nop => simp [evalStackStmt]
  | nil r =>
      have hupd := totalStackLen_updateStack s r []
      have hr := len_le_totalStackLen s r
      simp only [evalStackStmt, List.length_nil] at hupd ⊢
      omega
  | push r b =>
      have hupd := totalStackLen_updateStack s r (b :: s r)
      have hr := len_le_totalStackLen s r
      simp only [evalStackStmt, evalStackSteps, evalStackWithSteps, List.length_cons] at hupd ⊢
      omega
  | pop r =>
      have hupd := totalStackLen_updateStack s r (s r).tail
      have htl : (s r).tail.length ≤ (s r).length := by cases s r <;> simp
      have hr := len_le_totalStackLen s r
      simp only [evalStackStmt] at hupd ⊢
      omega
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [evalStackStmt, evalStackSteps_seq]
      have h1 := ih₁ s
      have h2 := ih₂ (evalStackStmt p₁ s)
      omega
  | ifTop r pE p₀ p₁ ihE ih₀ ih₁ =>
      cases hsr : s r with
      | nil =>
          have h1 := ihE s
          rw [evalStackSteps_ifTop_nil r pE p₀ p₁ hsr]
          simp [evalStackStmt, hsr]; omega
      | cons b bs =>
          cases b with
          | false =>
              have h1 := ih₀ s
              rw [evalStackSteps_ifTop_false r pE p₀ p₁ hsr]
              simp [evalStackStmt, hsr]; omega
          | true =>
              have h1 := ih₁ s
              rw [evalStackSteps_ifTop_true r pE p₀ p₁ hsr]
              simp [evalStackStmt, hsr]; omega
  | loop r body ih =>
      rw [evalStackStmt_loop, evalStackSteps_loop]
      have hk : ∀ k : Nat, totalStackLen (iterEval body k s) ≤ totalStackLen s + iterEvalSteps body k s := by
        intro k
        induction k with
        | zero => simp [iterEval, iterEvalSteps]
        | succ k ihk =>
            simp only [iterEval, iterEvalSteps]
            have h2 := ih (iterEval body k s)
            omega
      have := hk (s r).length
      omega

/-- Polynomial step and space simulation of any `StackStmt n` by `stackToSProg P`, parameterized
by `totalStackLen s + evalStackSteps P s + 1`. -/
theorem stackToSProg_runs_poly {n : Nat} (P : StackStmt n) :
    ∃ cT dT cM dM : Nat, ∀ (s : StackState n) (stk : Word),
      let E := totalStackLen s + evalStackSteps P s + 1
      sRun (stackToSProg P) (embedState n s [] stk) (embedState n (evalStackStmt P s) [] stk)
        (cT * E ^ dT) (stk.length + cM * E ^ dM) := by
  induction P with
  | nop =>
      refine ⟨1, 0, 1, 1, fun s stk => ?_⟩
      have htl : totalLen (embedState n s [] stk) = totalStackLen s + stk.length := by
        rw [totalLen_embedState]; simp
      exact ⟨0, totalLen (embedState n s [] stk), by simp,
        by rw [htl, Nat.pow_one, Nat.one_mul]; omega, SRuns.nop _⟩
  | nil r =>
      refine ⟨2, 1, 2, 1, fun s stk => ?_⟩
      have hc := clearS_run (liftFin r) (embedState n s [] stk)
      have htl : totalLen (embedState n s [] stk) = totalStackLen s + stk.length := by
        rw [totalLen_embedState]; simp
      have hval : embedState n s [] stk (liftFin r) = s r := embedState_liftFin s [] stk r
      have hr : (s r).length ≤ totalStackLen s := len_le_totalStackLen s r
      rw [htl, hval, supd_embed_reg] at hc
      exact sRun_mono hc (by simp; omega) (by simp; omega)
  | push r b =>
      refine ⟨1, 0, 2, 1, fun s stk => ?_⟩
      have htl : totalLen (embedState n s [] stk) = totalStackLen s + stk.length := by
        rw [totalLen_embedState]; simp
      have hval : embedState n s [] stk (liftFin r) = s r := embedState_liftFin s [] stk r
      have hp_raw : sRun (.push (liftFin r) b) (embedState n s [] stk)
          (supd (embedState n s [] stk) (liftFin r) (b :: embedState n s [] stk (liftFin r)))
          1 (totalStackLen s + stk.length + 1) :=
        ⟨1, totalLen (embedState n s [] stk) + 1, le_rfl, by rw [htl],
          SRuns.push (liftFin r) b (embedState n s [] stk)⟩
      rw [hval, supd_embed_reg] at hp_raw
      exact sRun_mono hp_raw (by simp) (by simp; omega)
  | pop r =>
      refine ⟨1, 0, 1, 1, fun s stk => ?_⟩
      have htl : totalLen (embedState n s [] stk) = totalStackLen s + stk.length := by
        rw [totalLen_embedState]; simp
      have hval : embedState n s [] stk (liftFin r) = s r := embedState_liftFin s [] stk r
      simp only [evalStackStmt, stackToSProg]
      cases hsr : s r with
      | nil =>
          have hn : sRun .nop (embedState n s [] stk) (embedState n (updateStack s r []) [] stk)
              0 (totalStackLen s + stk.length) := by
            have hupd : updateStack s r [] = s := by
              funext i; unfold updateStack; split_ifs with hi <;> simp [hi, hsr]
            rw [hupd, ← htl]
            exact ⟨0, _, le_rfl, le_rfl, SRuns.nop _⟩
          obtain ⟨t, m, ht, hm, hr⟩ := hn
          exact ⟨t + 1, max (totalLen (embedState n s [] stk)) m, by simp; omega,
            by rw [htl, Nat.pow_one, Nat.one_mul]; omega, SRuns.popNil (by rw [hval, hsr]) hr⟩
      | cons b bs =>
          have hs1 : supd (embedState n s [] stk) (liftFin r) bs = embedState n (updateStack s r bs) [] stk :=
            supd_embed_reg s r bs [] stk
          have hn : sRun .nop (supd (embedState n s [] stk) (liftFin r) bs)
              (embedState n (updateStack s r (b :: bs).tail) [] stk) 0 (totalStackLen s + stk.length) := by
            rw [hs1, List.tail_cons]
            have hle : totalLen (embedState n (updateStack s r bs) [] stk) ≤ totalStackLen s + stk.length := by
              rw [totalLen_embedState, List.length_nil, Nat.add_zero]
              have hu := totalStackLen_updateStack s r bs
              rw [hsr, List.length_cons] at hu; omega
            exact ⟨0, _, le_rfl, hle, SRuns.nop _⟩
          obtain ⟨t, m, ht, hm, hr⟩ := hn
          cases b
          · exact ⟨t + 1, max (totalLen (embedState n s [] stk)) m, by simp; omega,
              by rw [htl, Nat.pow_one, Nat.one_mul]; omega, SRuns.popCons (b := false) (by rw [hval, hsr]) hr⟩
          · exact ⟨t + 1, max (totalLen (embedState n s [] stk)) m, by simp; omega,
              by rw [htl, Nat.pow_one, Nat.one_mul]; omega, SRuns.popCons (b := true) (by rw [hval, hsr]) hr⟩
  | seq p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨cT1, dT1, cM1, dM1, h1⟩
      rcases ih₂ with ⟨cT2, dT2, cM2, dM2, h2⟩
      refine ⟨cT1 + cT2, max dT1 dT2, max cM1 cM2, max dM1 dM2, fun s stk => ?_⟩
      simp only [evalStackStmt, stackToSProg, evalStackSteps_seq]
      set s₁ := evalStackStmt p₁ s
      have hs1_len := totalStackLen_eval_le p₁ s
      set E := totalStackLen s + (evalStackSteps p₁ s + evalStackSteps p₂ s₁) + 1
      have hpos : 1 ≤ E := Nat.succ_pos _
      have hE1 : totalStackLen s + evalStackSteps p₁ s + 1 ≤ E := by
        dsimp only [E]; omega
      have hE2 : totalStackLen s₁ + evalStackSteps p₂ s₁ + 1 ≤ E := by
        dsimp only [E, s₁]; omega
      have hT1_p : cT1 * (totalStackLen s + evalStackSteps p₁ s + 1) ^ dT1 ≤
          cT1 * E ^ max dT1 dT2 :=
        Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left hE1 _)
          (Nat.pow_le_pow_right hpos (le_max_left _ _)))
      have hM1_p : stk.length + cM1 * (totalStackLen s + evalStackSteps p₁ s + 1) ^ dM1 ≤
          stk.length + cM1 * E ^ max dM1 dM2 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left hE1 _)
          (Nat.pow_le_pow_right hpos (le_max_left _ _)))) _
      have hT2_p : cT2 * (totalStackLen s₁ + evalStackSteps p₂ s₁ + 1) ^ dT2 ≤
          cT2 * E ^ max dT1 dT2 :=
        Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left hE2 _)
          (Nat.pow_le_pow_right hpos (le_max_right _ _)))
      have hM2_p : stk.length + cM2 * (totalStackLen s₁ + evalStackSteps p₂ s₁ + 1) ^ dM2 ≤
          stk.length + cM2 * E ^ max dM1 dM2 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left hE2 _)
          (Nat.pow_le_pow_right hpos (le_max_right _ _)))) _
      have hr1 := sRun_mono (h1 s stk) hT1_p hM1_p
      have hr2 := sRun_mono (h2 s₁ stk) hT2_p hM2_p
      have hM_max : max (stk.length + cM1 * E ^ max dM1 dM2) (stk.length + cM2 * E ^ max dM1 dM2) ≤
          stk.length + max cM1 cM2 * E ^ max dM1 dM2 := by
        apply max_le
        · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_left _ _)) _
        · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right _ _)) _
      have hT_add : cT1 * E ^ max dT1 dT2 + cT2 * E ^ max dT1 dT2 = (cT1 + cT2) * E ^ max dT1 dT2 :=
        (Nat.add_mul _ _ _).symm
      exact sRun_mono (sRun_seq hr1 hr2) (by rw [hT_add]) hM_max
  | ifTop r pE p₀ p₁ ihE ih₀ ih₁ =>
      rcases ihE with ⟨cTE, dTE, cME, dME, hE⟩
      rcases ih₀ with ⟨cT0, dT0, cM0, dM0, h0⟩
      rcases ih₁ with ⟨cT1, dT1, cM1, dM1, h1⟩
      let cT := max cTE (max cT0 cT1) + 2
      let dT := max dTE (max dT0 dT1)
      let cM := max cME (max cM0 cM1) + 1
      let dM := max dME (max dM0 (max dM1 1))
      refine ⟨cT, dT, cM, dM, fun s stk => ?_⟩
      have htl : totalLen (embedState n s [] stk) = totalStackLen s + stk.length := by
        rw [totalLen_embedState]; simp
      have hval : embedState n s [] stk (liftFin r) = s r := embedState_liftFin s [] stk r
      cases hsr : s r with
      | nil =>
          have he := hE s stk
          have hst_eq : evalStackStmt (.ifTop r pE p₀ p₁) s = evalStackStmt pE s := by
            simp [evalStackStmt, hsr]
          have hsp_eq := evalStackSteps_ifTop_nil r pE p₀ p₁ hsr
          let E0 := totalStackLen s + evalStackSteps pE s + 1
          have hE_eq : totalStackLen s + evalStackSteps (.ifTop r pE p₀ p₁) s + 1 = E0 + 1 := by
            rw [hsp_eq]; dsimp only [E0]; omega
          have hT : cTE * E0 ^ dTE + 1 ≤ cT * (E0 + 1) ^ dT := by
            have h1d : 1 ≤ (E0 + 1) ^ dT := Nat.one_le_pow _ _ (Nat.succ_pos _)
            have ha : cTE * E0 ^ dTE ≤ max cTE (max cT0 cT1) * (E0 + 1) ^ dT :=
              Nat.mul_le_mul (le_max_left _ _)
                (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ E0) dTE)
                  (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dTE (max dT0 dT1))))
            dsimp only [cT]; rw [Nat.add_mul]; omega
          have hM : max (totalStackLen s + stk.length) (stk.length + cME * E0 ^ dME) ≤
              stk.length + cM * (E0 + 1) ^ dM := by
            have htE : totalStackLen s ≤ (E0 + 1) ^ dM :=
              Nat.le_trans (by dsimp only [E0]; omega : totalStackLen s ≤ E0 + 1)
                (Nat.le_self_pow (by dsimp only [dM]; omega) _)
            have hpE : cME * E0 ^ dME ≤ max cME (max cM0 cM1) * (E0 + 1) ^ dM :=
              Nat.mul_le_mul (le_max_left _ _)
                (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ E0) dME)
                  (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dME _)))
            dsimp only [cM]; rw [Nat.add_mul, Nat.one_mul]; omega
          obtain ⟨t, m, ht, hm, hr⟩ := he
          change t ≤ cTE * E0 ^ dTE at ht
          change m ≤ stk.length + cME * E0 ^ dME at hm
          rw [hst_eq, hE_eq]
          exact ⟨t + 1, max (totalLen (embedState n s [] stk)) m,
            Nat.le_trans (Nat.succ_le_succ ht) hT,
            Nat.le_trans (max_le (by rw [htl]; exact le_max_left _ _)
              (le_trans hm (le_max_right _ _))) hM,
            SRuns.popNil (by rw [hval, hsr]) hr⟩
      | cons b bs =>
          have hback : supd (supd (embedState n s [] stk) (liftFin r) bs) (liftFin r)
              (b :: supd (embedState n s [] stk) (liftFin r) bs (liftFin r)) = embedState n s [] stk := by
            rw [supd_same]
            funext i; by_cases hi : i = liftFin r
            · subst hi; simp [hval, hsr]
            · simp [supd, hi]
          have hpush : sRun (.push (liftFin r) b) (supd (embedState n s [] stk) (liftFin r) bs)
              (embedState n s [] stk) 1 (totalStackLen s + stk.length) := by
            have hl : totalLen (supd (embedState n s [] stk) (liftFin r) bs) + 1 = totalStackLen s + stk.length := by
              have hm := totalLen_supd (embedState n s [] stk) (liftFin r) bs
              rw [htl, hval, hsr, List.length_cons] at hm; omega
            have hp_raw : sRun (.push (liftFin r) b) (supd (embedState n s [] stk) (liftFin r) bs)
                (supd (supd (embedState n s [] stk) (liftFin r) bs) (liftFin r)
                  (b :: supd (embedState n s [] stk) (liftFin r) bs (liftFin r)))
                1 (totalStackLen s + stk.length) :=
              ⟨1, totalLen (supd (embedState n s [] stk) (liftFin r) bs) + 1, le_rfl, by omega,
                SRuns.push _ _ _⟩
            rwa [hback] at hp_raw
          cases b with
          | false =>
              have hrun := sRun_seq hpush (h0 s stk)
              have hst_eq : evalStackStmt (.ifTop r pE p₀ p₁) s = evalStackStmt p₀ s := by
                simp [evalStackStmt, hsr]
              have hsp_eq := evalStackSteps_ifTop_false r pE p₀ p₁ hsr
              let E0 := totalStackLen s + evalStackSteps p₀ s + 1
              have hE_eq : totalStackLen s + evalStackSteps (.ifTop r pE p₀ p₁) s + 1 = E0 + 1 := by
                rw [hsp_eq]; dsimp only [E0]; omega
              have hT : 1 + cT0 * E0 ^ dT0 + 1 ≤ cT * (E0 + 1) ^ dT := by
                have h1d : 1 ≤ (E0 + 1) ^ dT := Nat.one_le_pow _ _ (Nat.succ_pos _)
                have ha : cT0 * E0 ^ dT0 ≤ max cTE (max cT0 cT1) * (E0 + 1) ^ dT :=
                  Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
                    (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ E0) dT0)
                      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left dT0 dT1) (le_max_right dTE _))))
                dsimp only [cT]; rw [Nat.add_mul]; omega
              have hM : max (totalStackLen s + stk.length) (max (totalStackLen s + stk.length)
                    (stk.length + cM0 * E0 ^ dM0)) ≤
                  stk.length + cM * (E0 + 1) ^ dM := by
                have ht0 : totalStackLen s ≤ (E0 + 1) ^ dM :=
                  Nat.le_trans (by dsimp only [E0]; omega : totalStackLen s ≤ E0 + 1)
                    (Nat.le_self_pow (by dsimp only [dM]; omega) _)
                have hp0 : cM0 * E0 ^ dM0 ≤ max cME (max cM0 cM1) * (E0 + 1) ^ dM :=
                  Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
                    (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ E0) dM0)
                      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left dM0 _) (le_max_right dME _))))
                dsimp only [cM]; rw [Nat.add_mul, Nat.one_mul]; omega
              obtain ⟨t, m, ht, hm, hr⟩ := hrun
              change t ≤ 1 + cT0 * E0 ^ dT0 at ht
              change m ≤ max (totalStackLen s + stk.length) (stk.length + cM0 * E0 ^ dM0) at hm
              rw [hst_eq, hE_eq]
              exact ⟨t + 1, max (totalLen (embedState n s [] stk)) m,
                Nat.le_trans (Nat.succ_le_succ ht) hT,
                Nat.le_trans (max_le (by rw [htl]; exact le_max_left _ _)
                  (le_trans hm (le_max_right _ _))) hM,
                SRuns.popCons (b := false) (by rw [hval, hsr]) hr⟩
          | true =>
              have hrun := sRun_seq hpush (h1 s stk)
              have hst_eq : evalStackStmt (.ifTop r pE p₀ p₁) s = evalStackStmt p₁ s := by
                simp [evalStackStmt, hsr]
              have hsp_eq := evalStackSteps_ifTop_true r pE p₀ p₁ hsr
              let E0 := totalStackLen s + evalStackSteps p₁ s + 1
              have hE_eq : totalStackLen s + evalStackSteps (.ifTop r pE p₀ p₁) s + 1 = E0 + 1 := by
                rw [hsp_eq]; dsimp only [E0]; omega
              have hT : 1 + cT1 * E0 ^ dT1 + 1 ≤ cT * (E0 + 1) ^ dT := by
                have h1d : 1 ≤ (E0 + 1) ^ dT := Nat.one_le_pow _ _ (Nat.succ_pos _)
                have ha : cT1 * E0 ^ dT1 ≤ max cTE (max cT0 cT1) * (E0 + 1) ^ dT :=
                  Nat.mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _))
                    (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ E0) dT1)
                      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right dT0 dT1) (le_max_right dTE _))))
                dsimp only [cT]; rw [Nat.add_mul]; omega
              have hM : max (totalStackLen s + stk.length) (max (totalStackLen s + stk.length)
                    (stk.length + cM1 * E0 ^ dM1)) ≤
                  stk.length + cM * (E0 + 1) ^ dM := by
                have ht1 : totalStackLen s ≤ (E0 + 1) ^ dM :=
                  Nat.le_trans (by dsimp only [E0]; omega : totalStackLen s ≤ E0 + 1)
                    (Nat.le_self_pow (by dsimp only [dM]; omega) _)
                have hp1 : cM1 * E0 ^ dM1 ≤ max cME (max cM0 cM1) * (E0 + 1) ^ dM :=
                  Nat.mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _))
                    (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ E0) dM1)
                      (Nat.pow_le_pow_right (Nat.succ_pos _)
                        (le_trans (le_max_left dM1 1) (le_trans (le_max_right dM0 _) (le_max_right dME _)))))
                dsimp only [cM]; rw [Nat.add_mul, Nat.one_mul]; omega
              obtain ⟨t, m, ht, hm, hr⟩ := hrun
              change t ≤ 1 + cT1 * E0 ^ dT1 at ht
              change m ≤ max (totalStackLen s + stk.length) (stk.length + cM1 * E0 ^ dM1) at hm
              rw [hst_eq, hE_eq]
              exact ⟨t + 1, max (totalLen (embedState n s [] stk)) m,
                Nat.le_trans (Nat.succ_le_succ ht) hT,
                Nat.le_trans (max_le (by rw [htl]; exact le_max_left _ _)
                  (le_trans hm (le_max_right _ _))) hM,
                SRuns.popCons (b := true) (by rw [hval, hsr]) hr⟩
  | loop r body ih =>
      rcases ih with ⟨cTb, dTb, cMb, dMb, hbody⟩
      refine ⟨5 + 6 + cTb + 10, max dTb 1 + 1, cMb + 5, max dMb 1, fun s stk => ?_⟩
      rw [evalStackStmt_loop, evalStackSteps_loop]
      set k₀ := (s r).length
      set E := totalStackLen s + (iterEvalSteps body k₀ s + 1) + 1
      have hcopy := copyLenS_run r s stk
      have hk_le_s : k₀ ≤ totalStackLen s := len_le_totalStackLen s r
      have hk_le_E : k₀ ≤ E := by omega
      let restoreCnt := SProg.seq (.push (flgFin n) true)
        (.whilePop (flgFin n) .nop
          (.pop (stkFin n) .nop .nop (.seq (.push (cntFin n) true) (.push (flgFin n) true))))
      let iterStep := SProg.seq (.push (stkFin n) false)
        (.seq (.whilePop (cntFin n) (.push (stkFin n) true) (.push (stkFin n) true))
          (.seq (stackToSProg body) restoreCnt))
      have hloop_k : ∀ k : Nat, k ≤ k₀ →
          let i := k₀ - k
          sRun (.whilePop (cntFin n) iterStep iterStep)
            (embedState n (iterEval body i s) (List.replicate k true) stk)
            (embedState n (iterEval body k₀ s) [] stk)
            (k * ((cTb + 10) * E ^ (max dTb 1)) + 1)
            (stk.length + (cMb + 3) * E ^ (max dMb 1)) := by
        intro k
        induction k with
        | zero =>
            intro hk i
            have hi : i = k₀ := by omega
            have hnil : sRun (.whilePop (cntFin n) iterStep iterStep)
                (embedState n (iterEval body k₀ s) [] stk)
                (embedState n (iterEval body k₀ s) [] stk)
                1 (totalStackLen (iterEval body k₀ s) + stk.length) := by
              have htl : totalLen (embedState n (iterEval body k₀ s) [] stk) =
                  totalStackLen (iterEval body k₀ s) + stk.length := by
                rw [totalLen_embedState]; simp
              rw [← htl]
              exact ⟨1, _, le_rfl, le_rfl, SRuns.whileNil (embedState_cntFin _ _ _)⟩
            have hlen_k0 : totalStackLen (iterEval body k₀ s) ≤ E := by
              have htl : ∀ t, totalStackLen (iterEval body t s) ≤ totalStackLen s + iterEvalSteps body t s := by
                intro t; induction t with
                | zero => simp [iterEval, iterEvalSteps]
                | succ t iht =>
                    simp only [iterEval, iterEvalSteps]
                    have := totalStackLen_eval_le body (iterEval body t s); omega
              have := htl k₀; omega
            have h1d : 1 ≤ E ^ max dMb 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
            have hE_le : E ≤ (cMb + 3) * E ^ max dMb 1 := by
              have hEd : E ≤ E ^ max dMb 1 := Nat.le_self_pow (by omega) E
              calc E ≤ 1 * E ^ max dMb 1 := by simpa using hEd
                _ ≤ (cMb + 3) * E ^ max dMb 1 := Nat.mul_le_mul_right _ (by omega)
            rw [hi]
            exact sRun_mono hnil (by simp) (by omega)
        | succ k ihk =>
            intro hk i
            have ih' := ihk (Nat.le_trans (Nat.le_succ k) hk)
            have hi1 : k₀ - k = i + 1 := by omega
            rw [hi1] at ih'
            let si := iterEval body i s
            let s_pop := embedState n si (List.replicate k true) stk
            have hcnt_top : embedState n si (List.replicate (k + 1) true) stk (cntFin n) =
                true :: List.replicate k true := by
              simp [List.replicate_succ]
            have hspop : supd (embedState n si (List.replicate (k + 1) true) stk) (cntFin n)
                (List.replicate k true) = s_pop := supd_embed_cnt si _ _ stk
            have hp1 : sRun (.push (stkFin n) false) s_pop
                (embedState n si (List.replicate k true) (false :: stk)) 1
                (totalStackLen si + k + stk.length + 1) := by
              have htl : totalLen s_pop = totalStackLen si + k + stk.length := by
                simp [s_pop, totalLen_embedState]
              have hp1_raw : sRun (.push (stkFin n) false) s_pop
                  (supd s_pop (stkFin n) (false :: s_pop (stkFin n))) 1 (totalLen s_pop + 1) :=
                ⟨1, totalLen s_pop + 1, le_rfl, le_rfl, SRuns.push (stkFin n) false s_pop⟩
              dsimp only [s_pop] at hp1_raw
              rw [embedState_stkFin, supd_embed_stk] at hp1_raw
              exact sRun_mono hp1_raw le_rfl (by rw [htl])
            have hmv := moveTrueS_run (show cntFin n ≠ stkFin n by simp [cntFin, stkFin, Fin.ext_iff]) k
              (embedState n si (List.replicate k true) (false :: stk))
              (embedState_cntFin _ _ _)
            have hmv_eq : supd (supd (embedState n si (List.replicate k true) (false :: stk)) (stkFin n)
                (List.replicate k true ++ (embedState n si (List.replicate k true) (false :: stk) (stkFin n))))
                (cntFin n) [] = embedState n si [] (List.replicate k true ++ false :: stk) := by
              rw [embedState_stkFin, supd_embed_stk, supd_embed_cnt]
            have htl_m : totalLen (embedState n si (List.replicate k true) (false :: stk)) =
                totalStackLen si + k + stk.length + 1 := by
              rw [totalLen_embedState, List.length_replicate, List.length_cons]; omega
            rw [hmv_eq, htl_m] at hmv
            have hb_run := hbody si (List.replicate k true ++ false :: stk)
            have hrest := restoreCntS_run k (evalStackStmt body si) stk
            have hsi_len : totalStackLen si + evalStackSteps body si + 1 ≤ E := by
              have htl : ∀ t, totalStackLen (iterEval body t s) ≤ totalStackLen s + iterEvalSteps body t s := by
                intro t; induction t with
                | zero => simp [iterEval, iterEvalSteps]
                | succ t iht =>
                    simp only [iterEval, iterEvalSteps]
                    have := totalStackLen_eval_le body (iterEval body t s); omega
              have hstep_sum : ∀ m t, t ≤ m → iterEvalSteps body t s ≤ iterEvalSteps body m s := by
                intro m t htm; induction htm with
                | refl => exact le_rfl
                | step _ ih => simp only [iterEvalSteps]; omega
              have hlt : i + 1 ≤ k₀ := by omega
              have hstep_le := hstep_sum k₀ (i + 1) hlt
              simp only [iterEvalSteps] at hstep_le
              have := htl i
              change totalStackLen (iterEval body i s) + evalStackSteps body (iterEval body i s) + 1 ≤
                totalStackLen s + (iterEvalSteps body k₀ s + 1) + 1
              omega
            have hsi_only : totalStackLen si ≤ E := by omega
            have hsi1_only : totalStackLen (evalStackStmt body si) ≤ E := by
              have := totalStackLen_eval_le body si; omega
            have hb_steps : cTb * (totalStackLen si + evalStackSteps body si + 1) ^ dTb ≤
                cTb * E ^ max dTb 1 :=
              Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left hsi_len dTb)
                (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dTb 1)))
            have hb_mem : (List.replicate k true ++ false :: stk).length +
                cMb * (totalStackLen si + evalStackSteps body si + 1) ^ dMb ≤
                stk.length + (cMb + 2) * E ^ max dMb 1 := by
              have hl : (List.replicate k true ++ false :: stk).length = k + 1 + stk.length := by
                simp [List.length_append, List.length_replicate, List.length_cons]; omega
              have hkp : k + 1 ≤ E := by omega
              have hkE : k + 1 ≤ E ^ max dMb 1 :=
                Nat.le_trans hkp (Nat.le_self_pow (by omega) E)
              have hmE : cMb * (totalStackLen si + evalStackSteps body si + 1) ^ dMb ≤
                  cMb * E ^ max dMb 1 :=
                Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left hsi_len dMb)
                  (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dMb 1)))
              have h1e : 1 ≤ E ^ max dMb 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
              calc (List.replicate k true ++ false :: stk).length +
                    cMb * (totalStackLen si + evalStackSteps body si + 1) ^ dMb
                  ≤ (k + 1 + stk.length) + cMb * E ^ max dMb 1 := by rw [hl]; exact Nat.add_le_add_left hmE _
                _ ≤ (E ^ max dMb 1 + stk.length) + cMb * E ^ max dMb 1 := by omega
                _ ≤ stk.length + (cMb + 2) * E ^ max dMb 1 := by
                    rw [show cMb + 2 = cMb + 1 + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
            have hstep_full : sRun iterStep s_pop (embedState n (iterEval body (i + 1) s) (List.replicate k true) stk)
                ((cTb + 10) * E ^ max dTb 1 - 1) (stk.length + (cMb + 3) * E ^ max dMb 1) := by
              have h34 := sRun_seq (sRun_mono hb_run hb_steps hb_mem) hrest
              have h234 := sRun_seq hmv h34
              have h1234 := sRun_seq hp1 h234
              change sRun iterStep s_pop (embedState n (evalStackStmt body si) (List.replicate k true) stk) _ _ at h1234
              change sRun iterStep s_pop (embedState n (evalStackStmt body si) (List.replicate k true) stk) _ _
              have hE1 : 1 ≤ E ^ max dTb 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
              have hE2 : E ≤ E ^ max dTb 1 := Nat.le_self_pow (by omega) E
              have hE2m : E ≤ E ^ max dMb 1 := Nat.le_self_pow (by omega) E
              have hT_tot : 1 + (2 * k + 1 + (cTb * E ^ max dTb 1 + (4 * k + 4))) ≤
                  (cTb + 10) * E ^ max dTb 1 - 1 := by
                have hk_p : k ≤ E ^ max dTb 1 := Nat.le_trans (by omega) hE2
                rw [Nat.add_mul]
                omega
              have hM_tot :
                  max (totalStackLen si + k + stk.length + 1)
                    (max (totalStackLen si + k + stk.length + 1 + k)
                      (max (stk.length + (cMb + 2) * E ^ max dMb 1)
                        (totalStackLen (evalStackStmt body si) + k + stk.length + 2))) ≤
                  stk.length + (cMb + 3) * E ^ max dMb 1 := by
                have h2k : totalStackLen si + 2 * k + 2 ≤ 3 * E ^ max dMb 1 := by omega
                have h1k : totalStackLen (evalStackStmt body si) + k + 2 ≤ 3 * E ^ max dMb 1 := by omega
                have hmul3 : (cMb + 3) * E ^ max dMb 1 = (cMb + 2) * E ^ max dMb 1 + E ^ max dMb 1 := by
                  rw [show cMb + 3 = (cMb + 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
                have hmul3' : (cMb + 3) * E ^ max dMb 1 = cMb * E ^ max dMb 1 + 3 * E ^ max dMb 1 := by
                  rw [Nat.add_mul]
                omega
              exact sRun_mono h1234 hT_tot hM_tot
            obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hstep_full
            obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih'
            have hE1 : 1 ≤ E ^ max dTb 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
            have hsucc : t1 + t2 + 1 ≤ (k + 1) * ((cTb + 10) * E ^ max dTb 1) + 1 := by
              rw [Nat.succ_mul]
              have hpos_ct : 1 ≤ (cTb + 10) * E ^ max dTb 1 := Nat.mul_pos (by omega) hE1
              omega
            refine ⟨t1 + t2 + 1, max (totalLen (embedState n si (List.replicate (k + 1) true) stk)) (max m1 m2),
              hsucc, ?_, SRuns.whileCons (b := true) hcnt_top (by rw [hspop]; exact hr1) hr2⟩
            have htl_st : totalLen (embedState n si (List.replicate (k + 1) true) stk) =
                totalStackLen si + (k + 1) + stk.length := by
              rw [totalLen_embedState, List.length_replicate]
            have hE2m : E ≤ E ^ max dMb 1 := Nat.le_self_pow (by omega) E
            have hst_m : totalStackLen si + (k + 1) ≤ (cMb + 3) * E ^ max dMb 1 := by
              rw [Nat.add_mul]; omega
            omega
      have hl_done := hloop_k k₀ le_rfl
      rw [Nat.sub_self] at hl_done
      have hfull := sRun_seq hcopy hl_done
      have hE1 : 1 ≤ E ^ (max dTb 1 + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hE_pow : E ≤ E ^ (max dTb 1 + 1) := Nat.le_self_pow (by omega) E
      have hT : 5 * k₀ + 2 + (k₀ * ((cTb + 10) * E ^ max dTb 1) + 1) ≤
          (5 + 6 + cTb + 10) * E ^ (max dTb 1 + 1) := by
        have h1 : 5 * k₀ + 3 ≤ 11 * E ^ (max dTb 1 + 1) := by omega
        have h2 : k₀ * ((cTb + 10) * E ^ max dTb 1) ≤ (cTb + 10) * E ^ (max dTb 1 + 1) := by
          calc k₀ * ((cTb + 10) * E ^ max dTb 1)
              ≤ E * ((cTb + 10) * E ^ max dTb 1) := Nat.mul_le_mul_right _ hk_le_E
            _ = (cTb + 10) * (E ^ max dTb 1 * E) := by ac_rfl
            _ = (cTb + 10) * E ^ (max dTb 1 + 1) := by rw [Nat.pow_succ]
        have hmul : (5 + 6 + cTb + 10) * E ^ (max dTb 1 + 1) =
            11 * E ^ (max dTb 1 + 1) + (cTb + 10) * E ^ (max dTb 1 + 1) := by
          rw [show 5 + 6 + cTb + 10 = 11 + (cTb + 10) by omega, Nat.add_mul]
        omega
      have hM : max (totalStackLen s + 2 * k₀ + stk.length) (stk.length + (cMb + 3) * E ^ max dMb 1) ≤
          stk.length + (cMb + 5) * E ^ max dMb 1 := by
        have hE2m : E ≤ E ^ max dMb 1 := Nat.le_self_pow (by omega) E
        have h1m : 1 ≤ E ^ max dMb 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hmul : (cMb + 5) * E ^ max dMb 1 = (cMb + 3) * E ^ max dMb 1 + 2 * E ^ max dMb 1 := by
          rw [show cMb + 5 = (cMb + 3) + 2 by omega, Nat.add_mul]
        have hmul5 : (cMb + 5) * E ^ max dMb 1 = cMb * E ^ max dMb 1 + 5 * E ^ max dMb 1 := by
          rw [Nat.add_mul]
        omega
      exact sRun_mono hfull hT hM

/-- Helper `SProg (n + 5)` clearing auxiliary stack slots `1..n` and `tmpFin (n + 1)` while
preserving output register `0`. -/
def clearTailSProg (n : Nat) : Nat → SProg (n + 5)
  | 0 => .whilePop (tmpFin (n + 1)) .nop .nop
  | k + 1 =>
      if hk : k + 1 < n + 1 then
        .seq (.whilePop ⟨k + 1, by omega⟩ .nop .nop) (clearTailSProg n k)
      else clearTailSProg n k

/-- Compiled machine block of `clearTailSProg` has strictly positive length. -/
theorem clearTailSProg_len_pos (n k : Nat) :
    0 < (compileSProg (clearTailSProg n k)).len := by
  induction k with
  | zero =>
      simp only [clearTailSProg, compileSProg, Block.loop_len, Block.seq2_len,
        testSlotNonEmpty, Block.branch3_len]
      omega
  | succ k ih =>
      unfold clearTailSProg
      by_cases hk : k + 1 < n + 1
      · simp only [hk, ↓reduceDIte, compileSProg, Block.seq_len]
        omega
      · simp only [hk, ↓reduceDIte]
        exact ih

/-- `clearTailSProg n k` zeroes stack registers `1..k` while leaving register `0` intact. -/
theorem clearTailSProg_run (n : Nat) :
    ∀ (k : Nat), k ≤ n →
      ∀ (s : StackState (n + 1)),
        sRun (clearTailSProg n k) (embedState (n + 1) s [] [])
          (embedState (n + 1) (fun i => if i.val = 0 then s 0 else if i.val ≤ k then [] else s i) [] [])
          (totalStackLen s + k + 1) (totalStackLen s) := by
  intro k
  induction k with
  | zero =>
      intro _ s
      have hclr := clearS_run (tmpFin (n + 1)) (embedState (n + 1) s [] [])
      have htl : totalLen (embedState (n + 1) s [] []) = totalStackLen s := by
        simp [totalLen_embedState]
      have hval : embedState (n + 1) s [] [] (tmpFin (n + 1)) = [] := embedState_tmpFin _ _ _
      have hself : supd (embedState (n + 1) s [] []) (tmpFin (n + 1)) [] =
          embedState (n + 1) (fun i => if i.val = 0 then s 0 else if i.val ≤ 0 then [] else s i) [] [] := by
        funext i; unfold supd embedState tmpFin
        by_cases ht : i = ⟨n + 1 + 1, by omega⟩
        · subst ht; simp
        · by_cases hi : i.val < n + 1
          · simp only [ht, ↓reduceIte, hi, ↓reduceDIte]
            by_cases hi0 : i.val = 0
            · simp [hi0]
            · have hpos : ¬ i.val ≤ 0 := by omega
              simp [hi0, hpos]
          · simp [ht, hi]
      rw [hval, htl, List.length_nil, hself] at hclr
      exact sRun_mono hclr (by omega) le_rfl
  | succ k ih =>
      intro hk s
      have hlt : k + 1 < n + 1 := by omega
      unfold clearTailSProg
      simp only [hlt, ↓reduceDIte]
      let r : Fin (n + 1) := ⟨k + 1, hlt⟩
      have hc := clearS_run (liftFin r) (embedState (n + 1) s [] [])
      have htl : totalLen (embedState (n + 1) s [] []) = totalStackLen s := by
        simp [totalLen_embedState]
      have hval : embedState (n + 1) s [] [] (liftFin r) = s r := embedState_liftFin _ _ _ _
      rw [htl, hval, supd_embed_reg] at hc
      have ih' := ih (by omega) (updateStack s r [])
      have hts : totalStackLen (updateStack s r []) + (s r).length = totalStackLen s := by
        have hm := totalStackLen_updateStack s r []
        simp at hm
        exact hm
      have hfin : embedState (n + 1) (fun i =>
          if i.val = 0 then updateStack s r [] 0
          else if i.val ≤ k then [] else updateStack s r [] i) [] [] =
          embedState (n + 1) (fun i =>
            if i.val = 0 then s 0 else if i.val ≤ k + 1 then [] else s i) [] [] := by
        funext i; unfold embedState updateStack r
        by_cases hi : i.val < n + 1
        · simp only [hi, ↓reduceDIte]
          by_cases h0 : i.val = 0
          · have hne : (⟨i.val, hi⟩ : Fin (n + 1)) ≠ ⟨k + 1, hlt⟩ := by
              intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
            have hi0 : i = 0 := Fin.ext h0
            simp [hi0]
          · by_cases hle : i.val ≤ k
            · have hle1 : i.val ≤ k + 1 := by omega
              simp [h0, hle, hle1]
            · by_cases heq : i.val = k + 1
              · have h1 : (⟨i.val, hi⟩ : Fin (n + 1)) = ⟨k + 1, hlt⟩ := Fin.ext heq
                have hle1 : i.val ≤ k + 1 := by omega
                simp [h0, hle, h1, hle1]
              · have h1 : (⟨i.val, hi⟩ : Fin (n + 1)) ≠ ⟨k + 1, hlt⟩ :=
                  fun h => heq (congrArg Fin.val h)
                have hle1 : ¬ i.val ≤ k + 1 := by omega
                simp [h0, hle, h1, hle1]
        · simp [hi]
      rw [hfin] at ih'
      exact sRun_mono (sRun_seq hc ih') (by omega) (by omega)

end StackCompilation

/-- Soundness of Kristiansen & Niggl (2004): every `μ = 0` imperative stack function is computable
in physical binary transducer polynomial time (`BMPolyTimeFn`). -/
theorem inStackMuZero_implies_bmPolyTimeFn {f : Word → Word} (hf : InStackMuZero f) :
    BMPolyTimeFn f := by
  rcases hf with ⟨n, P, hmu, hspec⟩
  obtain ⟨cL, dL, hL⟩ := muZero_steps_poly P (Nat.eq_zero_of_le_zero hmu)
  obtain ⟨cT, dT, cM, dM, hS⟩ := stackToSProg_runs_poly P
  refine bmPolyTimeFn_of_sprog (k := n + 4) (stackToSProg P)
    (cT * (cL + 1) ^ dT) ((dL + 1) * dT) (cM * (cL + 1) ^ dM) ((dL + 1) * dM) (fun x => ?_)
  have hinit : initSState (n + 4) x = embedState (n + 1) (initStackState n x) [] [] := by
    funext i; unfold initSState embedState initStackState
    by_cases hi : i.val < n + 1
    · by_cases h0 : i.val = 0 <;> simp [hi, h0]
    · have h0 : i.val ≠ 0 := by omega
      simp [hi, h0]
  have htot : totalStackLen (initStackState n x) = x.length := by
    unfold totalStackLen initStackState
    rw [List.finRange_succ, List.map_cons, List.sum_cons]
    have hz : ((List.finRange n).map fun j => (if j.succ.val = 0 then x else []).length) =
        (List.finRange n).map fun _ => 0 :=
      List.map_congr_left fun j _ => by simp
    simp only [Fin.val_zero, ↓reduceIte, List.map_map, Function.comp_def] at hz ⊢
    rw [hz, sum_list_const_eq, Nat.mul_zero, Nat.add_zero]
  have hE : totalStackLen (initStackState n x) + evalStackSteps P (initStackState n x) + 1 ≤
      (cL + 1) * (x.length + 1) ^ (dL + 1) := by
    have hs := hL (initStackState n x)
    rw [htot] at hs
    have hpow1 : x.length + 1 ≤ (x.length + 1) ^ (dL + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero dL) (x.length + 1)
    have hpow2 : (x.length + 1) ^ dL ≤ (x.length + 1) ^ (dL + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dL)
    have hcmul : cL * (x.length + 1) ^ dL ≤ cL * (x.length + 1) ^ (dL + 1) :=
      Nat.mul_le_mul_left cL hpow2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨t, m, ht, hm, hrun⟩ := hS (initStackState n x) []
  simp only [List.length_nil, Nat.zero_add] at ht hm
  refine ⟨t, m, embedState (n + 1) (evalStackStmt P (initStackState n x)) [] [],
    ?_, ?_, by rw [hinit]; exact hrun, ?_⟩
  · calc t ≤ cT * (totalStackLen (initStackState n x) + evalStackSteps P (initStackState n x) + 1) ^ dT := ht
      _ ≤ cT * ((cL + 1) * (x.length + 1) ^ (dL + 1)) ^ dT :=
          Nat.mul_le_mul_left cT (Nat.pow_le_pow_left hE dT)
      _ = (cT * (cL + 1) ^ dT) * (x.length + 1) ^ ((dL + 1) * dT) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  · calc m ≤ cM * (totalStackLen (initStackState n x) + evalStackSteps P (initStackState n x) + 1) ^ dM := hm
      _ ≤ cM * ((cL + 1) * (x.length + 1) ^ (dL + 1)) ^ dM :=
          Nat.mul_le_mul_left cM (Nat.pow_le_pow_left hE dM)
      _ = (cM * (cL + 1) ^ dM) * (x.length + 1) ^ ((dL + 1) * dM) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  · simp [embedState, hspec x]

end PNP.KristiansenNigglSoundness
