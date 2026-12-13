/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.DeterministicQueryLiftingCore
import PNP.RandomizedQueryAndCommCore

/-!
# Monotone Decision Trees, Alternation, & Boundary Decompositions (`AJS23`)

Foundational data structures, hypercube alternation calculus, monotone decompositions, and
adaptive / non-adaptive / non-deterministic / randomized monotone decision tree models for
Amireddy, Jayasurya, & Sarma, *Power of Decision Trees with Monotone Queries*
(`https://arxiv.org/abs/2301.00136`, *COCOON '20*):

1. **Hypercube Order, Chains, & Suffix Alternation (`Section 1`):**
   - `leVec`, `strictLeVec`, `wtVec`, `IsMonotoneFn`, `IsChain`, `chainAlt`, computable
     `suffixAlt`, and `alt f = suffixAlt f zeroVec`.
   - Exact chain-maximality characterization (`alt_eq_max_chainAlt`) and parity invariants
     (`suffixAlt_mod_two`) used in Appendix A.1.
2. **Monotone Boundary Decompositions (`Section 2` — `Lemma 3.1`, `Prop 3.1`, `Prop 3.2`):**
   - `IsMonotoneDecomp`, `IsBoundaryChain`, and optimality lower bound
     `monotone_decomp_lower_bound` (`alt f + [f 0^n = true] ≤ fs.length`).
   - Constructive inlined Appendix A.1 `ajs23_lemma3_1`, `suffixAlt_peel_top`, four-way equivalence
     `ajs23_prop3_1`, and uniform-alternation uniqueness `ajs23_prop3_2`.
3. **Monotone Decision Trees, Lists, NMDTs, & RMDTs (`Section 3` — `Lemma 6.1`):**
   - `MDT`, `NonAdaptiveMDT`, `MDL`, `NMDT1`, `NMDT2` (`ajs23_lemma6_1` height-`2` equivalence),
     `RMDT`, and `WRMDT`, together with direct bridges to
     `DeterministicQueryLiftingCore.QueryDT` and `RandomizedQueryAndCommCore.RandDT`.
-/

set_option autoImplicit false

namespace PNP.AJS23MonotoneDecisionTreeCore

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtLeaves dtComputeFn)
open PNP.RandomizedQueryAndCommCore (FinDist RandDT)

/-! ## Section 1: Boolean Hypercube Order, Monotonicity, Chains, and Alternation -/

section HypercubeAlternation

/-- All-zeros assignment `0^n : Assignment n`. -/
def zeroVec {n : Nat} : Assignment n := fun _ => false

/-- All-ones assignment `1^n : Assignment n`. -/
def oneVec {n : Nat} : Assignment n := fun _ => true

/-- Computable pointwise Boolean partial order `x ⪯ y` on `{0, 1}^n`. -/
def leVec {n : Nat} (x y : Assignment n) : Bool :=
  (List.finRange n).all (fun i => !x i || y i)

/-- Strict hypercube order `x ≺ y` (`x ⪯ y` and `x ≠ y`). -/
def strictLeVec {n : Nat} (x y : Assignment n) : Bool :=
  leVec x y && !(List.finRange n).all (fun i => x i == y i)

/-- Hamming weight `wt(x)` of an assignment `x : Assignment n`. -/
def wtVec {n : Nat} (x : Assignment n) : Nat :=
  (List.finRange n).countP (fun i => x i)

/-- Every `x : Assignment n` lies in `allAssignments n`. -/
theorem mem_allAssignments : ∀ {n : Nat} (x : Assignment n), x ∈ allAssignments n
  | 0, x => by
      have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [hx]; exact List.mem_cons_self
  | n + 1, x => by
      dsimp only [allAssignments]
      let f : Assignment n := fun j => x j.succ
      have hf : f ∈ allAssignments n := mem_allAssignments f
      have hre : x = fun i => Fin.cases (x 0) f i := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      cases hx0 : x 0 with
      | false =>
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩
      | true =>
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩

/-- Pointwise characterization of `leVec`. -/
theorem leVec_iff {n : Nat} (x y : Assignment n) :
    leVec x y = true ↔ ∀ i : Fin n, x i = true → y i = true := by
  simp only [leVec, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    true_implies]
  constructor
  · intro h i hi
    rcases h i with h0 | h1
    · rw [hi] at h0; cases h0
    · exact h1
  · intro h i
    cases hxi : x i with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h i hxi)

/-- Pointwise characterization of `strictLeVec`. -/
theorem strictLeVec_iff {n : Nat} (x y : Assignment n) :
    strictLeVec x y = true ↔ (∀ i : Fin n, x i = true → y i = true) ∧ x ≠ y := by
  simp only [strictLeVec, Bool.and_eq_true, Bool.not_eq_true', leVec_iff]
  constructor
  · rintro ⟨hle, hall⟩
    refine ⟨hle, fun h => ?_⟩
    subst h
    have ht : (List.finRange n).all (fun i => x i == x i) = true := by
      simp [List.all_eq_true]
    rw [ht] at hall
    cases hall
  · rintro ⟨hle, hne⟩
    refine ⟨hle, ?_⟩
    by_cases hall : (List.finRange n).all (fun i => x i == y i) = true
    · exfalso
      simp only [List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at hall
      exact hne (funext hall)
    · exact Bool.eq_false_iff.mpr hall

/-- Reflexivity of `leVec`. -/
@[simp] theorem leVec_refl {n : Nat} (x : Assignment n) : leVec x x = true :=
  (leVec_iff x x).mpr fun _ h => h

/-- Transitivity of `leVec`. -/
theorem leVec_trans {n : Nat} {x y z : Assignment n}
    (hxy : leVec x y = true) (hyz : leVec y z = true) : leVec x z = true :=
  (leVec_iff x z).mpr fun i hx => (leVec_iff y z).mp hyz i ((leVec_iff x y).mp hxy i hx)

/-- Antisymmetry of `leVec`. -/
theorem leVec_antisymm {n : Nat} {x y : Assignment n}
    (hxy : leVec x y = true) (hyx : leVec y x = true) : x = y := by
  funext i
  cases hxi : x i <;> cases hyi : y i
  · rfl
  · exact absurd ((leVec_iff y x).mp hyx i hyi) (by rw [hxi]; decide)
  · exact absurd ((leVec_iff x y).mp hxy i hxi) (by rw [hyi]; decide)
  · rfl

/-- `zeroVec` is below every assignment. -/
@[simp] theorem zeroVec_leVec {n : Nat} (x : Assignment n) : leVec zeroVec x = true :=
  (leVec_iff zeroVec x).mpr fun _ h => by simp [zeroVec] at h

/-- Every assignment is below `oneVec`. -/
@[simp] theorem leVec_oneVec {n : Nat} (x : Assignment n) : leVec x oneVec = true :=
  (leVec_iff x oneVec).mpr fun _ _ => rfl

/-- Transitivity of `strictLeVec`. -/
theorem strictLeVec_trans {n : Nat} {x y z : Assignment n}
    (hxy : strictLeVec x y = true) (hyz : strictLeVec y z = true) :
    strictLeVec x z = true := by
  rw [strictLeVec_iff] at hxy hyz ⊢
  refine ⟨fun i hi => hyz.1 i (hxy.1 i hi), fun heq => hxy.2 ?_⟩
  subst heq
  exact leVec_antisymm ((leVec_iff _ _).mpr hxy.1) ((leVec_iff _ _).mpr hyz.1)

/-- Strict order `strictLeVec` implies `leVec`. -/
theorem leVec_of_strictLeVec {n : Nat} {x y : Assignment n} (h : strictLeVec x y = true) :
    leVec x y = true :=
  (leVec_iff x y).mpr ((strictLeVec_iff x y).mp h).1

/-- Any two distinct ordered assignments satisfy `strictLeVec`. -/
theorem strictLeVec_of_le_ne {n : Nat} {x y : Assignment n}
    (hle : leVec x y = true) (hne : x ≠ y) : strictLeVec x y = true :=
  (strictLeVec_iff x y).mpr ⟨(leVec_iff x y).mp hle, hne⟩

/-- Upper bound `wtVec x ≤ n`. -/
theorem wtVec_le {n : Nat} (x : Assignment n) : wtVec x ≤ n := by
  unfold wtVec
  calc (List.finRange n).countP (fun i => x i)
      ≤ (List.finRange n).length := List.countP_le_length
    _ = n := List.length_finRange

private theorem countP_mono_lt {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p a = true → q a = true) →
      (l.countP p ≤ l.countP q) ∧
      ((∃ a ∈ l, p a = false ∧ q a = true) → l.countP p < l.countP q)
  | [], _ => ⟨Nat.le_refl 0, fun ⟨_, ha, _⟩ => absurd ha List.not_mem_nil⟩
  | a :: as, h => by
      have ha : p a = true → q a = true := h a List.mem_cons_self
      have ih := countP_mono_lt p q as (fun b hb => h b (List.mem_cons_of_mem a hb))
      simp only [List.countP_cons]
      constructor
      · cases hpa : p a with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            cases q a <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;> omega
        | true =>
            have hqa := ha hpa
            simp only [hqa, ↓reduceIte]; omega
      · rintro ⟨b, hb, hbp, hbq⟩
        rcases List.mem_cons.mp hb with rfl | hbs
        · simp only [hbp, hbq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        · have hlt := ih.2 ⟨b, hbs, hbp, hbq⟩
          cases hpa : p a with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              cases q a <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;> omega
          | true =>
              have hqa := ha hpa
              simp only [hqa, ↓reduceIte]; omega

/-- Monotonicity of `wtVec` under `leVec`. -/
theorem wtVec_le_of_leVec {n : Nat} {x y : Assignment n} (h : leVec x y = true) :
    wtVec x ≤ wtVec y :=
  (countP_mono_lt x y (List.finRange n) (fun i _ => (leVec_iff x y).mp h i)).1

/-- Strict increase `wtVec x < wtVec y` under `strictLeVec x y`. -/
theorem strictLeVec_wt_lt {n : Nat} {x y : Assignment n} (h : strictLeVec x y = true) :
    wtVec x < wtVec y := by
  obtain ⟨hle, hne⟩ := (strictLeVec_iff x y).mp h
  have hex : ∃ i ∈ List.finRange n, x i = false ∧ y i = true := by
    by_contra hno
    rw [not_exists] at hno
    apply hne
    funext i
    cases hxi : x i with
    | true => exact (hle i hxi).symm
    | false =>
        cases hyi : y i with
        | false => rfl
        | true => exact absurd ⟨List.mem_finRange i, hxi, hyi⟩ (hno i)
  exact (countP_mono_lt x y (List.finRange n) (fun i _ => hle i)).2 hex

/-- Monotonicity predicate for Boolean functions `Assignment n → Bool`. -/
def IsMonotoneFn {n : Nat} (f : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, leVec x y = true → f x = true → f y = true

/-- Constant functions are monotone. -/
theorem isMonotoneFn_const {n : Nat} (b : Bool) : IsMonotoneFn (fun _ : Assignment n => b) :=
  fun _ _ _ h => h

/-- Input coordinate projection `fun x => x i` is monotone. -/
theorem isMonotoneFn_proj {n : Nat} (i : Fin n) : IsMonotoneFn (fun x : Assignment n => x i) :=
  fun _ _ hxy hx => (leVec_iff _ _).mp hxy i hx

/-- Pointwise conjunction preserves monotonicity. -/
theorem isMonotoneFn_and {n : Nat} {f g : Assignment n → Bool}
    (hf : IsMonotoneFn f) (hg : IsMonotoneFn g) : IsMonotoneFn (fun x => f x && g x) := by
  intro x y hxy h
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨hf x y hxy h.1, hg x y hxy h.2⟩

/-- Pointwise disjunction preserves monotonicity. -/
theorem isMonotoneFn_or {n : Nat} {f g : Assignment n → Bool}
    (hf : IsMonotoneFn f) (hg : IsMonotoneFn g) : IsMonotoneFn (fun x => f x || g x) := by
  intro x y hxy h
  simp only [Bool.or_eq_true] at h ⊢
  exact h.elim (fun h1 => Or.inl (hf x y hxy h1)) (fun h2 => Or.inr (hg x y hxy h2))

/-- Threshold predicate `wtVec x ≥ k` is monotone. -/
theorem isMonotoneFn_threshold {n : Nat} (k : Nat) :
    IsMonotoneFn (fun x : Assignment n => decide (k ≤ wtVec x)) := by
  intro x y hxy hx
  simp only [decide_eq_true_eq] at hx ⊢
  exact le_trans hx (wtVec_le_of_leVec hxy)

/-- Increasing chain predicate in the Boolean hypercube `{0, 1}^n`. -/
def IsChain {n : Nat} : List (Assignment n) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => strictLeVec x y = true ∧ IsChain (y :: rest)

/-- Number of alternations (value flips) of `f` along a chain `xs`. -/
def chainAlt {n : Nat} (f : Assignment n → Bool) : List (Assignment n) → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if f x != f y then 1 else 0) + chainAlt f (y :: rest)

/-- Every adjacent element in a chain is strictly below the tail head. -/
theorem isChain_cons_le_last {n : Nat} {f : Assignment n → Bool} :
    ∀ (x : Assignment n) (xs : List (Assignment n)),
      IsChain (x :: xs) → ∀ z ∈ xs, strictLeVec x z = true
  | _, [], _ => fun _ h => absurd h List.not_mem_nil
  | x, y :: rest, ⟨hxy, hrest⟩ => by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hxy
      · exact strictLeVec_trans hxy (isChain_cons_le_last (f := f) y rest hrest z hmem)

/-- Bounded-fuel suffix alternation `a_f(x)` maximizing `chainAlt f` over chains starting at `x`. -/
def suffixAltFuel {n : Nat} (f : Assignment n → Bool) : Nat → Assignment n → Nat
  | 0, _ => 0
  | fuel + 1, x =>
      (allAssignments n).foldl
        (fun acc y =>
          if strictLeVec x y then
            max acc ((if f x != f y then 1 else 0) + suffixAltFuel f fuel y)
          else acc)
        0

/-- Maximum number of alternations of `f` along any chain starting at `x`. -/
def suffixAlt {n : Nat} (f : Assignment n → Bool) (x : Assignment n) : Nat :=
  suffixAltFuel f (n - wtVec x) x

/-- Alternation `alt(f)` of a Boolean function `f : Assignment n → Bool` (`suffixAlt f 0^n`). -/
def alt {n : Nat} (f : Assignment n → Bool) : Nat :=
  suffixAlt f zeroVec

/-- Fuel independence for `suffixAltFuel` whenever `n - wtVec x ≤ fuel`. -/
theorem suffixAltFuel_eq_of_ge {n : Nat} (f : Assignment n → Bool) :
    ∀ (fuel₁ fuel₂ : Nat) (x : Assignment n),
      n - wtVec x ≤ fuel₁ → n - wtVec x ≤ fuel₂ →
      suffixAltFuel f fuel₁ x = suffixAltFuel f fuel₂ x
  | 0, fuel₂, x, h1, h2 => by
      have hwx : wtVec x = n := by have := wtVec_le x; omega
      have hno : ∀ y : Assignment n, strictLeVec x y = false := by
        intro y
        by_contra ht
        simp only [Bool.not_eq_false] at ht
        have hlt := strictLeVec_wt_lt ht
        have hle := wtVec_le y
        omega
      cases fuel₂ with
      | zero => rfl
      | succ fuel₂ =>
          dsimp only [suffixAltFuel]
          have hfold : ∀ (l : List (Assignment n)) (init : Nat),
              l.foldl (fun acc y =>
                if strictLeVec x y then
                  max acc ((if f x != f y then 1 else 0) + suffixAltFuel f fuel₂ y)
                else acc) init = init := by
            intro l init
            induction l generalizing init with
            | nil => rfl
            | cons a as ih =>
                simp only [List.foldl_cons, hno a, Bool.false_eq_true, ↓reduceIte, ih]
          exact (hfold (allAssignments n) 0).symm
  | fuel₁ + 1, 0, x, h1, h2 =>
      (suffixAltFuel_eq_of_ge f 0 (fuel₁ + 1) x h2 h1).symm
  | fuel₁ + 1, fuel₂ + 1, x, h1, h2 => by
      dsimp only [suffixAltFuel]
      have hfold : ∀ (l : List (Assignment n)) (init : Nat),
          l.foldl (fun acc y =>
            if strictLeVec x y then
              max acc ((if f x != f y then 1 else 0) + suffixAltFuel f fuel₁ y)
            else acc) init =
          l.foldl (fun acc y =>
            if strictLeVec x y then
              max acc ((if f x != f y then 1 else 0) + suffixAltFuel f fuel₂ y)
            else acc) init := by
        intro l init
        induction l generalizing init with
        | nil => rfl
        | cons y ys ih =>
            simp only [List.foldl_cons]
            cases hxy : strictLeVec x y with
            | false => exact ih init
            | true =>
                have hlt := strictLeVec_wt_lt hxy
                have hle := wtVec_le y
                have hy1 : n - wtVec y ≤ fuel₁ := by omega
                have hy2 : n - wtVec y ≤ fuel₂ := by omega
                rw [suffixAltFuel_eq_of_ge f fuel₁ fuel₂ y hy1 hy2]
                exact ih _
      exact hfold (allAssignments n) 0

private theorem foldl_max_step_ge {α : Type} (p : α → Bool) (g : α → Nat) :
    ∀ (l : List α) (init : Nat),
      init ≤ l.foldl (fun acc y => if p y then max acc (g y) else acc) init ∧
      (∀ y ∈ l, p y = true → g y ≤ l.foldl (fun acc y => if p y then max acc (g y) else acc) init)
  | [], init => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | a :: as, init => by
      let step := fun acc y => if p y then max acc (g y) else acc
      have ih1 := foldl_max_step_ge p g as (step init a)
      have hstep : init ≤ step init a := by
        dsimp only [step]
        cases p a <;> simp
      refine ⟨le_trans hstep ih1.1, fun y hy hpy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · have hga : g y ≤ step init y := by
          dsimp only [step]
          simp [hpy]
        exact le_trans hga ih1.1
      · exact ih1.2 y hmem hpy

private theorem foldl_max_step_witness {α : Type} (p : α → Bool) (g : α → Nat) :
    ∀ (l : List α) (init : Nat),
      l.foldl (fun acc y => if p y then max acc (g y) else acc) init = init ∨
      ∃ y ∈ l, p y = true ∧
        l.foldl (fun acc y => if p y then max acc (g y) else acc) init = g y
  | [], init => Or.inl rfl
  | a :: as, init => by
      let step := fun acc y => if p y then max acc (g y) else acc
      rcases foldl_max_step_witness p g as (step init a) with heq | ⟨y, hy, hpy, hgy⟩
      · cases hpa : p a with
        | false =>
            have hst : step init a = init := by simp [step, hpa]
            exact Or.inl (heq.trans hst)
        | true =>
            have hst : step init a = max init (g a) := by simp [step, hpa]
            by_cases hle : init ≤ g a
            · have hga : step init a = g a := by rw [hst, Nat.max_eq_right hle]
              exact Or.inr ⟨a, List.mem_cons_self, hpa, heq.trans hga⟩
            · have hgi : step init a = init := by rw [hst, Nat.max_eq_left (Nat.le_of_not_le hle)]
              exact Or.inl (heq.trans hgi)
      · exact Or.inr ⟨y, List.mem_cons_of_mem a hy, hpy, hgy⟩

/-- One-step inequality along `x ≺ y` for `suffixAlt`. -/
theorem suffixAlt_step_le {n : Nat} (f : Assignment n → Bool) {x y : Assignment n}
    (hxy : strictLeVec x y = true) :
    (if f x != f y then 1 else 0) + suffixAlt f y ≤ suffixAlt f x := by
  have hwt := strictLeVec_wt_lt hxy
  have hwy := wtVec_le y
  have hfuel : 0 < n - wtVec x := by omega
  obtain ⟨k, hk⟩ : ∃ k, n - wtVec x = k + 1 := ⟨n - wtVec x - 1, by omega⟩
  have hle_y : n - wtVec y ≤ k := by omega
  unfold suffixAlt
  rw [hk]
  dsimp only [suffixAltFuel]
  rw [← suffixAltFuel_eq_of_ge f k (n - wtVec y) y hle_y (Nat.le_refl _)]
  exact (foldl_max_step_ge (fun z => strictLeVec x z)
    (fun z => (if f x != f z then 1 else 0) + suffixAltFuel f k z)
    (allAssignments n) 0).2 y (mem_allAssignments y) hxy

/-- Monotonicity of `suffixAlt` (`x ⪯ y → suffixAlt f y ≤ suffixAlt f x`). -/
theorem suffixAlt_mono {n : Nat} (f : Assignment n → Bool) {x y : Assignment n}
    (hxy : leVec x y = true) : suffixAlt f y ≤ suffixAlt f x := by
  by_cases heq : x = y
  · subst heq; exact Nat.le_refl _
  · have hlt := strictLeVec_of_le_ne hxy heq
    exact le_trans (Nat.le_add_left _ _) (suffixAlt_step_le f hlt)

/-- Upper bound `chainAlt f (x :: xs) ≤ suffixAlt f x` for any chain starting at `x`. -/
theorem chainAlt_le_suffixAlt {n : Nat} (f : Assignment n → Bool) :
    ∀ (x : Assignment n) (xs : List (Assignment n)),
      IsChain (x :: xs) → chainAlt f (x :: xs) ≤ suffixAlt f x
  | _, [], _ => Nat.zero_le _
  | x, y :: rest, ⟨hxy, hrest⟩ => by
      have ih := chainAlt_le_suffixAlt f y rest hrest
      have hst := suffixAlt_step_le f hxy
      dsimp only [chainAlt]
      omega

/-- Every chain satisfies `chainAlt f xs ≤ alt f`. -/
theorem chainAlt_le_alt {n : Nat} (f : Assignment n → Bool) :
    ∀ xs : List (Assignment n), IsChain xs → chainAlt f xs ≤ alt f
  | [], _ => Nat.zero_le _
  | x :: rest, hch => by
      by_cases hx0 : x = zeroVec
      · subst hx0
        exact chainAlt_le_suffixAlt f zeroVec rest hch
      · have h0x : strictLeVec zeroVec x = true :=
          strictLeVec_of_le_ne (zeroVec_leVec x) (Ne.symm hx0)
        have hch' : IsChain (zeroVec :: x :: rest) := ⟨h0x, hch⟩
        have hle := chainAlt_le_suffixAlt f zeroVec (x :: rest) hch'
        dsimp only [chainAlt] at hle
        exact le_trans (Nat.le_add_left _ _) hle

/-- Every `x` admits a valid chain starting at `x` realizing `suffixAlt f x`. -/
theorem suffixAlt_exists_chain {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    ∃ xs : List (Assignment n), IsChain (x :: xs) ∧ chainAlt f (x :: xs) = suffixAlt f x := by
  suffices h : ∀ (fuel : Nat) (x : Assignment n), n - wtVec x ≤ fuel →
      ∃ xs : List (Assignment n), IsChain (x :: xs) ∧
        chainAlt f (x :: xs) = suffixAltFuel f fuel x by
    exact h (n - wtVec x) x (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
      intro x _
      exact ⟨[], trivial, rfl⟩
  | succ fuel ih =>
      intro x hx
      dsimp only [suffixAltFuel]
      rcases foldl_max_step_witness (fun y => strictLeVec x y)
          (fun y => (if f x != f y then 1 else 0) + suffixAltFuel f fuel y)
          (allAssignments n) 0 with hzero | ⟨y, _, hxy, hval⟩
      · rw [hzero]
        exact ⟨[], trivial, rfl⟩
      · have hwt := strictLeVec_wt_lt hxy
        have hy : n - wtVec y ≤ fuel := by omega
        obtain ⟨ys, hch_y, halt_y⟩ := ih y hy
        refine ⟨y :: ys, ⟨hxy, hch_y⟩, ?_⟩
        dsimp only [chainAlt]
        rw [halt_y, hval]

/-- Exact characterization of `alt f`: there exists a chain from `0^n` achieving `alt f`. -/
theorem alt_exists_chain {n : Nat} (f : Assignment n → Bool) :
    ∃ xs : List (Assignment n), IsChain (zeroVec :: xs) ∧ chainAlt f (zeroVec :: xs) = alt f :=
  suffixAlt_exists_chain f zeroVec

/-- Alternation is invariant under pointwise Boolean negation. -/
theorem suffixAlt_not {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    suffixAlt (fun z => !f z) x = suffixAlt f x := by
  have hch : ∀ xs : List (Assignment n), chainAlt (fun z => !f z) xs = chainAlt f xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
        cases rest with
        | nil => rfl
        | cons b bs =>
            dsimp only [chainAlt] at ih ⊢
            have hne : ((!f a) != (!f b)) = (f a != f b) := by cases f a <;> cases f b <;> rfl
            rw [hne, ih]
  obtain ⟨xs1, h1, ha1⟩ := suffixAlt_exists_chain f x
  obtain ⟨xs2, h2, ha2⟩ := suffixAlt_exists_chain (fun z => !f z) x
  have hle1 : suffixAlt f x ≤ suffixAlt (fun z => !f z) x := by
    rw [← ha1, ← hch (x :: xs1)]
    exact chainAlt_le_suffixAlt (fun z => !f z) x xs1 h1
  have hle2 : suffixAlt (fun z => !f z) x ≤ suffixAlt f x := by
    rw [← ha2, hch (x :: xs2)]
    exact chainAlt_le_suffixAlt f x xs2 h2
  exact Nat.le_antisymm hle2 hle1

/-- `alt (¬f) = alt f`. -/
theorem alt_not {n : Nat} (f : Assignment n → Bool) : alt (fun z => !f z) = alt f :=
  suffixAlt_not f zeroVec

private theorem bne_eq_true_of_ne {a b : Bool} (h : a ≠ b) : (a != b) = true := by
  cases a <;> cases b <;> simp_all

/-- Parity of `chainAlt f (x :: xs)` equals `f x != f last`. -/
theorem chainAlt_parity {n : Nat} (f : Assignment n → Bool) :
    ∀ (x : Assignment n) (xs : List (Assignment n)),
      (chainAlt f (x :: xs) % 2 = 1) ↔
        (f x != f ((x :: xs).getLast (List.cons_ne_nil x xs)))
  | x, [] => by simp [chainAlt]
  | x, y :: rest => by
      have ih := chainAlt_parity f y rest
      have hlast : (x :: y :: rest).getLast (List.cons_ne_nil x (y :: rest)) =
          (y :: rest).getLast (List.cons_ne_nil y rest) := rfl
      rw [hlast]
      dsimp only [chainAlt]
      set tail := (y :: rest).getLast (List.cons_ne_nil y rest)
      have hpar_y : chainAlt f (y :: rest) % 2 = 0 ∨ chainAlt f (y :: rest) % 2 = 1 := by omega
      cases hpar_y with
      | inl h0 =>
          have hyft : f y = f tail := by
            cases hy : f y <;> cases ht : f tail <;>
              first | rfl | (exfalso; have := ih.mpr (by simp [hy, ht]); omega)
          cases hfx : f x <;> cases hfy : f y <;> simp_all [Nat.add_mod]
      | inr h1 =>
          have hyft : f y ≠ f tail := by
            intro h; have := ih.mp h1; simp [h] at this
          cases hfx : f x <;> cases hfy : f y <;> cases hft : f tail <;>
            simp_all [Nat.add_mod]

/-- Parity of `suffixAlt f x` is determined by `f x != f oneVec`. -/
theorem suffixAlt_mod_two {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    (suffixAlt f x % 2 = 1) ↔ (f x != f oneVec) := by
  obtain ⟨xs, hch, halt⟩ := suffixAlt_exists_chain f x
  let z := (x :: xs).getLast (List.cons_ne_nil x xs)
  have hz_eq : f z = f oneVec := by
    by_contra hne
    have hzx_ne : z ≠ oneVec := fun h => hne (congrArg f h)
    have happend : ∀ (a : Assignment n) (as : List (Assignment n)),
        IsChain (a :: as) →
        (a :: as).getLast (List.cons_ne_nil a as) ≠ oneVec →
        IsChain (a :: (as ++ [oneVec])) ∧
        chainAlt f (a :: (as ++ [oneVec])) =
          chainAlt f (a :: as) +
          (if f ((a :: as).getLast (List.cons_ne_nil a as)) != f oneVec then 1 else 0) := by
      intro a as
      induction as generalizing a with
      | nil =>
          intro _ ha_ne
          refine ⟨⟨strictLeVec_of_le_ne (leVec_oneVec a) ha_ne, trivial⟩, ?_⟩
          simp [chainAlt]
      | cons b bs ih =>
          intro hch_ab hlast_ne
          have hlast_eq : (a :: b :: bs).getLast (List.cons_ne_nil a (b :: bs)) =
              (b :: bs).getLast (List.cons_ne_nil b bs) := rfl
          have ih_b := ih b hch_ab.2 (by simpa [hlast_eq] using hlast_ne)
          refine ⟨⟨hch_ab.1, ih_b.1⟩, ?_⟩
          simp only [List.cons_append, chainAlt, hlast_eq] at ih_b ⊢
          rw [ih_b.2]
          omega
    have hext := happend x xs hch hzx_ne
    have hle := chainAlt_le_suffixAlt f x (xs ++ [oneVec]) hext.1
    have hdiff : (f z != f oneVec) = true := bne_eq_true_of_ne hne
    rw [hext.2, halt] at hle
    change suffixAlt f x + (if f z != f oneVec then 1 else 0) ≤ suffixAlt f x at hle
    rw [hdiff] at hle
    simp at hle
  have hpar := chainAlt_parity f x xs
  change (chainAlt f (x :: xs) % 2 = 1) ↔ (f x != f z) at hpar
  rw [halt, hz_eq] at hpar
  exact hpar

/-- Parity gap: if `f x = f zeroVec` and `suffixAlt f x < alt f`, then `suffixAlt f x + 1 < alt f`. -/
theorem suffixAlt_lt_alt_parity {n : Nat} (f : Assignment n → Bool) {x : Assignment n}
    (h0 : f x = f zeroVec) (hlt : suffixAlt f x < alt f) :
    suffixAlt f x + 1 < alt f := by
  have hx := suffixAlt_mod_two f x
  have hzero := suffixAlt_mod_two f zeroVec
  change (alt f % 2 = 1) ↔ (f zeroVec != f oneVec) at hzero
  rw [h0] at hx
  have hmod : suffixAlt f x % 2 = alt f % 2 := by
    by_cases hpar : f zeroVec != f oneVec
    · rw [hx.mpr hpar, hzero.mpr hpar]
    · have ha : suffixAlt f x % 2 ≠ 1 := fun h => hpar (hx.mp h)
      have hb : alt f % 2 ≠ 1 := fun h => hpar (hzero.mp h)
      omega
  omega

end HypercubeAlternation

/-! ## Section 2: Monotone Boundary Decompositions (`Lemma 3.1`, `Prop 3.1`, `Prop 3.2`) -/

section MonotoneDecompositions

/-- Pointwise XOR of a list of Boolean functions on assignment `x`. -/
def evalXor {n : Nat} (fs : List (Assignment n → Bool)) (x : Assignment n) : Bool :=
  fs.foldl (fun acc g => xor acc (g x)) false

private theorem evalXor_foldl_shift {n : Nat} (fs : List (Assignment n → Bool))
    (x : Assignment n) (init : Bool) :
    fs.foldl (fun acc g => xor acc (g x)) init = xor init (evalXor fs x) := by
  induction fs generalizing init with
  | nil => simp [evalXor]
  | cons g gs ih =>
      simp only [evalXor, List.foldl_cons, Bool.false_xor] at ih ⊢
      rw [ih (xor init (g x)), ih (g x), Bool.xor_assoc]

/-- Empty-list evaluation of `evalXor`. -/
@[simp] theorem evalXor_nil {n : Nat} (x : Assignment n) :
    evalXor [] x = false := rfl

/-- Unfolding `evalXor` on `g :: gs`. -/
@[simp] theorem evalXor_cons {n : Nat} (g : Assignment n → Bool)
    (gs : List (Assignment n → Bool)) (x : Assignment n) :
    evalXor (g :: gs) x = xor (g x) (evalXor gs x) := by
  simp only [evalXor, List.foldl_cons, Bool.false_xor]
  exact evalXor_foldl_shift gs x (g x)

/-- Distributivity of `evalXor` over `List.append`. -/
@[simp] theorem evalXor_append {n : Nat} (fs₁ fs₂ : List (Assignment n → Bool))
    (x : Assignment n) :
    evalXor (fs₁ ++ fs₂) x = xor (evalXor fs₁ x) (evalXor fs₂ x) := by
  induction fs₁ with
  | nil => simp [evalXor]
  | cons g gs ih =>
      rw [List.cons_append, evalXor_cons, evalXor_cons, ih, Bool.xor_assoc]

/-- A list of monotone functions `fs` satisfies the boundary-implication property if every member
is monotone and `fs[i] ⇒ fs[i+1]` pointwise along adjacent pairs. -/
def IsBoundaryChain {n : Nat} (fs : List (Assignment n → Bool)) : Prop :=
  (∀ g ∈ fs, IsMonotoneFn g) ∧
  ∀ (i : Nat) (hi : i + 1 < fs.length) (x : Assignment n),
    fs[i] x = true → fs[i + 1] x = true

/-- Pointwise implication between indexed entries of a boundary chain. -/
theorem isBoundaryChain_imp_of_le {n : Nat} {fs : List (Assignment n → Bool)}
    (hbc : IsBoundaryChain fs) :
    ∀ {i j : Nat} (hi : i < fs.length) (hj : j < fs.length),
      i ≤ j → ∀ x : Assignment n, fs[i] x = true → fs[j] x = true := by
  intro i j hi hj hij x hax
  have hsub : ∀ (d : Nat) (k : Nat), k = i + d → ∀ (hk : k < fs.length), fs[k] x = true := by
    intro d
    induction d with
    | zero => intro k hk _; subst hk; simpa using hax
    | succ d ih =>
        intro k hk hlt
        subst hk
        exact hbc.2 (i + d) hlt x (ih (i + d) rfl (by omega))
  exact hsub (j - i) j (by omega) hj

/-- A list of monotone functions whose XOR computes `f`. -/
def IsMonotoneDecomp {n : Nat} (f : Assignment n → Bool)
    (fs : List (Assignment n → Bool)) : Prop :=
  (∀ g ∈ fs, IsMonotoneFn g) ∧ ∀ x : Assignment n, evalXor fs x = f x

/-- Counts monotone functions in `fs` switching `false → true` across `(u, v)`. -/
private def edgeFlips {n : Nat} (fs : List (Assignment n → Bool)) (u v : Assignment n) : Nat :=
  (fs.filter (fun g => !g u && g v)).length

private theorem edgeFlips_step {n : Nat} (fs : List (Assignment n → Bool))
    (hmono : ∀ g ∈ fs, IsMonotoneFn g) {u v : Assignment n} (huv : leVec u v = true) :
    (fs.filter (fun g => !g u)).length =
      (fs.filter (fun g => !g v)).length + edgeFlips fs u v ∧
    (evalXor fs u != evalXor fs v) = decide (edgeFlips fs u v % 2 = 1) := by
  induction fs with
  | nil => simp [edgeFlips, evalXor]
  | cons g gs ih =>
      have hg := hmono g List.mem_cons_self
      obtain ⟨ih_len, ih_xor⟩ := ih (fun g' hg' => hmono g' (List.mem_cons_of_mem g hg'))
      dsimp only [edgeFlips] at ih_len ih_xor ⊢
      cases hgu : g u with
      | true =>
          have hgv : g v = true := hg u v huv hgu
          simp only [List.filter_cons, evalXor_cons, hgu, hgv, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.true_xor]
          exact ⟨ih_len, by
            cases he1 : evalXor gs u <;> cases he2 : evalXor gs v <;> simp_all⟩
      | false =>
          cases hgv : g v with
          | false =>
              simp only [List.filter_cons, evalXor_cons, hgu, hgv, Bool.not_false,
                Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, Bool.false_xor]
              exact ⟨by omega, ih_xor⟩
          | true =>
              simp only [List.filter_cons, evalXor_cons, hgu, hgv, Bool.not_false,
                Bool.not_true, Bool.and_true, ↓reduceIte, Bool.false_eq_true, List.length_cons,
                Bool.false_xor, Bool.true_xor]
              refine ⟨by omega, ?_⟩
              have hmod : (edgeFlips gs u v + 1) % 2 = 1 ↔ edgeFlips gs u v % 2 ≠ 1 := by omega
              cases he1 : evalXor gs u <;> cases he2 : evalXor gs v <;> simp_all [Nat.add_mod]

/-- Monotone functions change value at most once along any chain. -/
private theorem evalXor_chainAlt_le {n : Nat}
    (fs : List (Assignment n → Bool)) (hmono : ∀ g ∈ fs, IsMonotoneFn g) :
    ∀ (xs : List (Assignment n)), IsChain xs →
      chainAlt (evalXor fs) xs ≤
        match xs with
        | [] => 0
        | a :: _ => (fs.filter (fun g => !g a)).length
  | [], _ => Nat.zero_le _
  | [_], _ => Nat.zero_le _
  | a :: b :: rest, hch => by
      obtain ⟨hlen, hxor⟩ := edgeFlips_step fs hmono (leVec_of_strictLeVec hch.1)
      have ih := evalXor_chainAlt_le fs hmono (b :: rest) hch.2
      dsimp only at ih ⊢
      have hst : (if evalXor fs a != evalXor fs b then 1 else 0) = edgeFlips fs a b % 2 := by
        rw [hxor]; by_cases h : edgeFlips fs a b % 2 = 1 <;> simp [h]; omega
      have hsum : chainAlt (evalXor fs) (a :: b :: rest) =
          (if evalXor fs a != evalXor fs b then 1 else 0) + chainAlt (evalXor fs) (b :: rest) := rfl
      rw [hsum, hst, hlen]
      have : edgeFlips fs a b % 2 ≤ edgeFlips fs a b := by omega
      omega

private theorem evalXor_eq_false_of_all_false {n : Nat} (l : List (Assignment n → Bool))
    (x : Assignment n) (hl : ∀ g ∈ l, g x = false) : evalXor l x = false := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
      rw [evalXor_cons, hl g List.mem_cons_self,
        ih (fun g' hg' => hl g' (List.mem_cons_of_mem g hg'))]
      rfl

private theorem length_filter_lt_of_false {α : Type} (p : α → Bool) :
    ∀ (l : List α) (a : α), a ∈ l → p a = false → (l.filter p).length < l.length
  | b :: as, a, ha, hpa => by
      simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp ha with rfl | hm
      · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
        have := List.length_filter_le p as
        omega
      · have ih := length_filter_lt_of_false p as a hm hpa
        cases hpb : p b
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte, List.length_cons]; omega

/-- **Optimality Property (`Definition 3.1`):** Any monotone decomposition of `f` has length at
least `alt f + (if f zeroVec then 1 else 0)`. -/
theorem monotone_decomp_lower_bound {n : Nat} {f : Assignment n → Bool}
    {fs : List (Assignment n → Bool)} (hdec : IsMonotoneDecomp f fs) :
    alt f + (if f zeroVec then 1 else 0) ≤ fs.length := by
  obtain ⟨xs, hch, halt⟩ := alt_exists_chain f
  have heq_alt : chainAlt (evalXor fs) (zeroVec :: xs) = alt f := by
    rw [← halt]
    clear hch halt
    have hcongr : ∀ zs : List (Assignment n), chainAlt (evalXor fs) zs = chainAlt f zs := by
      intro zs
      induction zs with
      | nil => rfl
      | cons a rest ih =>
          cases rest with
          | nil => rfl
          | cons b bs => simp only [chainAlt, hdec.2 a, hdec.2 b] at ih ⊢; rw [ih]
    exact hcongr (zeroVec :: xs)
  have hbound := evalXor_chainAlt_le fs hdec.1 (zeroVec :: xs) hch
  dsimp only at hbound
  rw [heq_alt] at hbound
  cases hf0 : f zeroVec with
  | false =>
      have hlen : (fs.filter (fun g => !g zeroVec)).length ≤ fs.length := List.length_filter_le _ _
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact le_trans hbound hlen
  | true =>
      have hex1 : ∃ g ∈ fs, g zeroVec = true := by
        by_contra hno
        rw [not_exists] at hno
        have hzero : evalXor fs zeroVec = false := evalXor_eq_false_of_all_false fs zeroVec
          (fun g hg => Bool.eq_false_iff.mpr fun hgt => hno g ⟨hg, hgt⟩)
        rw [hdec.2, hf0] at hzero
        cases hzero
      have hlt : (fs.filter (fun g => !g zeroVec)).length < fs.length := by
        obtain ⟨g₀, hg₀, hg0t⟩ := hex1
        exact length_filter_lt_of_false (fun g => !g zeroVec) fs g₀ hg₀ (by simp [hg0t])
      simp only [↓reduceIte]
      omega

/-- Explicit canonical boundary functions `g_i(x) := (suffixAlt f x < i + 1)` for `0 ≤ i < k`. -/
def boundaryFuncs {n : Nat} (f : Assignment n → Bool) (k : Nat) : List (Assignment n → Bool) :=
  (List.range k).map (fun i x => decide (suffixAlt f x < i + 1))

private theorem boundaryFuncs_getElem {n : Nat} (f : Assignment n → Bool) (k i : Nat)
    (xs : List (Assignment n → Bool)) (hxs : xs = boundaryFuncs f k)
    (hi : i < xs.length) (x : Assignment n) :
    xs[i] x = decide (suffixAlt f x < i + 1) := by
  have hget := List.getElem?_eq_getElem hi
  have hki : i < k := by subst hxs; simpa [boundaryFuncs] using hi
  have hmap : xs[i]? = some (fun x => decide (suffixAlt f x < i + 1)) := by
    rw [hxs]; dsimp only [boundaryFuncs]
    rw [List.getElem?_map, List.getElem?_range hki]; rfl
  rw [hmap] at hget
  exact congrFun (Option.some.inj hget).symm x

/-- Every function in `boundaryFuncs f k` is monotone and forms a boundary chain. -/
theorem boundaryFuncs_isBoundaryChain {n : Nat} (f : Assignment n → Bool) (k : Nat) :
    IsBoundaryChain (boundaryFuncs f k) := by
  constructor
  · intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    intro x y hxy hx
    simp only [decide_eq_true_eq] at hx ⊢
    exact lt_of_le_of_lt (suffixAlt_mono f hxy) hx
  · intro i hi x hix
    rw [boundaryFuncs_getElem f k i (boundaryFuncs f k) rfl (by omega) x, decide_eq_true_eq] at hix
    rw [boundaryFuncs_getElem f k (i + 1) (boundaryFuncs f k) rfl hi x, decide_eq_true_eq]
    omega

/-- Evaluates `evalXor` on `boundaryFuncs f k` in terms of `k` and `suffixAlt f x`. -/
theorem evalXor_boundaryFuncs {n : Nat} (f : Assignment n → Bool) (k : Nat) (x : Assignment n) :
    evalXor (boundaryFuncs f k) x =
      decide (suffixAlt f x < k ∧ (k - suffixAlt f x) % 2 = 1) := by
  set s := suffixAlt f x
  induction k with
  | zero => simp [boundaryFuncs]
  | succ k ih =>
      dsimp only [boundaryFuncs]
      rw [List.range_succ, List.map_append, List.map_singleton, evalXor_append, evalXor_cons,
        evalXor_nil, Bool.xor_false]
      change xor (evalXor (boundaryFuncs f k) x) (decide (s < k + 1)) =
        decide (s < k + 1 ∧ (k + 1 - s) % 2 = 1)
      have ih' : evalXor (boundaryFuncs f k) x = decide (s < k ∧ (k - s) % 2 = 1) := ih
      rw [ih']
      by_cases hsk : s < k
      · have hsk1 : s < k + 1 := by omega
        by_cases hmod : (k - s) % 2 = 1
        · have hmod1 : (k + 1 - s) % 2 ≠ 1 := by omega
          simp [hsk, hsk1, hmod, hmod1]
        · have hmod1 : (k + 1 - s) % 2 = 1 := by omega
          simp [hsk, hsk1, hmod, hmod1]
      · by_cases heq : s = k
        · have hlt1 : s < k + 1 := by omega
          have hmod1 : (k + 1 - s) % 2 = 1 := by omega
          simp [hsk, hlt1, hmod1]
        · have h2 : ¬ (s < k + 1) := by omega
          simp [hsk, h2]

/-- Canonical optimal boundary decomposition of any Boolean function `f` (`Lemma 3.1`). -/
def canonicalBoundaryDecomp {n : Nat} (f : Assignment n → Bool) : List (Assignment n → Bool) :=
  boundaryFuncs f (alt f) ++ (if f zeroVec then [fun _ => true] else [])

/-- Appending `const true` to a boundary chain yields a boundary chain. -/
theorem isBoundaryChain_append_const_true {n : Nat} {fs : List (Assignment n → Bool)}
    (hbc : IsBoundaryChain fs) : IsBoundaryChain (fs ++ [fun _ => true]) := by
  constructor
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hbc.1 g h
    · simp only [List.mem_singleton] at h
      subst h
      intro _ _ _ _; rfl
  · intro i hi x hix
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < fs.length
    · rw [List.getElem_append_left (by omega)] at hix
      rw [List.getElem_append_left hlt]
      exact hbc.2 i hlt x hix
    · have heq : i + 1 = fs.length := by omega
      simp [List.getElem_append_right (by omega : fs.length ≤ i + 1)]

/-- Prepending `const false` to a boundary chain yields a boundary chain. -/
theorem isBoundaryChain_cons_const_false {n : Nat} {fs : List (Assignment n → Bool)}
    (hbc : IsBoundaryChain fs) : IsBoundaryChain ((fun _ => false) :: fs) := by
  constructor
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · intro _ _ _ h'; cases h'
    · exact hbc.1 g h
  · intro i hi x hix
    cases i with
    | zero => simp at hix
    | succ j =>
        simp only [List.length_cons] at hi
        exact hbc.2 j (by omega) x hix

/-- **`Lemma 3.1` (Constructive Monotone Decomposition with Implication & Optimality):**
Every Boolean function `f` admits an explicit boundary chain of length `alt f + [f 0^n = true]`
whose XOR equals `f`. -/
theorem ajs23_lemma3_1 {n : Nat} (f : Assignment n → Bool) :
    IsBoundaryChain (canonicalBoundaryDecomp f) ∧
    IsMonotoneDecomp f (canonicalBoundaryDecomp f) ∧
    (canonicalBoundaryDecomp f).length = alt f + (if f zeroVec then 1 else 0) := by
  have hbc0 := boundaryFuncs_isBoundaryChain f (alt f)
  have heval0 : ∀ x, evalXor (boundaryFuncs f (alt f)) x = xor (f zeroVec) (f x) := by
    intro x
    rw [evalXor_boundaryFuncs]
    have hle : suffixAlt f x ≤ alt f := suffixAlt_mono f (zeroVec_leVec x)
    have hpar_x := suffixAlt_mod_two f x
    have hpar_0 : (alt f % 2 = 1) ↔ (f zeroVec != f oneVec) := suffixAlt_mod_two f zeroVec
    by_cases hlt : suffixAlt f x < alt f
    · simp only [hlt, true_and]
      have hdiff_mod : ((alt f - suffixAlt f x) % 2 = 1) ↔ (f zeroVec != f x) := by
        cases hfx : f x <;> cases hf0 : f zeroVec <;> cases hf1 : f oneVec <;>
          simp_all <;> omega
      cases hfx : f x <;> cases hf0 : f zeroVec
      · have : (alt f - suffixAlt f x) % 2 ≠ 1 := fun h => by
          have := hdiff_mod.mp h; simp [hfx, hf0] at this
        simp [this]
      · have : (alt f - suffixAlt f x) % 2 = 1 := hdiff_mod.mpr (by simp [hfx, hf0])
        simp [this]
      · have : (alt f - suffixAlt f x) % 2 = 1 := hdiff_mod.mpr (by simp [hfx, hf0])
        simp [this]
      · have : (alt f - suffixAlt f x) % 2 ≠ 1 := fun h => by
          have := hdiff_mod.mp h; simp [hfx, hf0] at this
        simp [this]
    · have heq : suffixAlt f x = alt f := by omega
      have hfx0 : f x = f zeroVec := by
        rw [heq] at hpar_x
        cases hfx : f x <;> cases hf0 : f zeroVec <;> cases hf1 : f oneVec <;>
          first | rfl | (exfalso; simp_all)
      simp [hlt, hfx0]
  cases hf0 : f zeroVec with
  | false =>
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · simpa [canonicalBoundaryDecomp, hf0] using hbc0
      · simpa [canonicalBoundaryDecomp, hf0] using hbc0.1
      · intro x
        simpa [canonicalBoundaryDecomp, hf0] using heval0 x
      · simp [canonicalBoundaryDecomp, boundaryFuncs, hf0]
  | true =>
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · simpa [canonicalBoundaryDecomp, hf0] using isBoundaryChain_append_const_true hbc0
      · simpa [canonicalBoundaryDecomp, hf0] using (isBoundaryChain_append_const_true hbc0).1
      · intro x
        simp only [canonicalBoundaryDecomp, hf0, ↓reduceIte]
        rw [evalXor_append, evalXor_cons, evalXor_nil, Bool.xor_false, heval0 x, hf0]
        cases f x <;> rfl
      · simp [canonicalBoundaryDecomp, boundaryFuncs, hf0]

/-- **Appendix A.1 Inductive Peeling Step:** removing the last boundary function `g_{k-1}` reduces
alternation by exactly `1` when `f zeroVec = false` and `alt f ≥ 1`. -/
theorem suffixAlt_peel_top {n : Nat} (f : Assignment n → Bool) (hf0 : f zeroVec = false)
    (hk : 1 ≤ alt f) :
    let gLast : Assignment n → Bool := fun x => decide (suffixAlt f x < alt f)
    let f' : Assignment n → Bool := fun x => !f x && gLast x
    f' zeroVec = false ∧ alt f' = alt f - 1 := by
  intro gLast f'
  have hg0 : gLast zeroVec = false := by simp [gLast, alt]
  have hf'0 : f' zeroVec = false := by simp [f', hf0, hg0]
  refine ⟨hf'0, ?_⟩
  have hdec : IsMonotoneDecomp f' ((boundaryFuncs f (alt f)).take (alt f - 1)) := by
    constructor
    · intro g hg
      exact (boundaryFuncs_isBoundaryChain f (alt f)).1 g (List.mem_of_mem_take hg)
    · intro x
      have hsplit : boundaryFuncs f (alt f) =
          (boundaryFuncs f (alt f)).take (alt f - 1) ++ [gLast] := by
        have hlen : (boundaryFuncs f (alt f)).length = alt f := by simp [boundaryFuncs]
        have heq := List.take_append_drop (alt f - 1) (boundaryFuncs f (alt f))
        have hdrop : (boundaryFuncs f (alt f)).drop (alt f - 1) = [gLast] := by
          rw [List.drop_eq_getElem_cons (by rw [hlen]; omega)]
          have hnil : (boundaryFuncs f (alt f)).drop (alt f - 1 + 1) = [] := by
            apply List.drop_eq_nil_of_le
            rw [hlen]; omega
          rw [hnil]
          congr 1
          have hi_lt : alt f - 1 < (boundaryFuncs f (alt f)).length := by
            rw [hlen]; omega
          funext z
          rw [boundaryFuncs_getElem f (alt f) (alt f - 1) (boundaryFuncs f (alt f)) rfl hi_lt z]
          dsimp only [gLast]
          congr 1
          have : alt f - 1 + 1 = alt f := by omega
          rw [this]
        rw [← hdrop]
        exact heq.symm
      have hfull := (ajs23_lemma3_1 f).2.1.2 x
      simp only [canonicalBoundaryDecomp, hf0, Bool.false_eq_true, ↓reduceIte,
        List.append_nil] at hfull
      rw [hsplit, evalXor_append, evalXor_cons, evalXor_nil, Bool.xor_false] at hfull
      have hsub : evalXor ((boundaryFuncs f (alt f)).take (alt f - 1)) x =
          xor (f x) (gLast x) := by
        revert hfull
        generalize evalXor ((boundaryFuncs f (alt f)).take (alt f - 1)) x = e
        generalize f x = b
        generalize gLast x = g
        cases e <;> cases b <;> cases g <;> simp
      rw [hsub]
      by_cases hg : gLast x = true
      · simp [f', hg]
      · have hgf : gLast x = false := Bool.eq_false_iff.mpr hg
        have heq_sa : suffixAlt f x = alt f := by
          have hmono : suffixAlt f x ≤ alt f := suffixAlt_mono f (zeroVec_leVec x)
          simp only [gLast, decide_eq_false_iff_not, not_lt] at hgf
          omega
        have hfx : f x = false := by
          have hx := suffixAlt_mod_two f x
          have h0 : (alt f % 2 = 1) ↔ (f zeroVec != f oneVec) := suffixAlt_mod_two f zeroVec
          rw [heq_sa] at hx
          rw [hf0] at h0
          cases hfxv : f x <;> cases hf1 : f oneVec
          · rfl
          · rfl
          · rw [hfxv, hf1] at hx; rw [hf1] at h0
            by_cases hm : alt f % 2 = 1 <;> simp [hm] at hx h0
          · rw [hfxv, hf1] at hx; rw [hf1] at h0
            by_cases hm : alt f % 2 = 1 <;> simp [hm] at hx h0
        simp [f', hgf, hfx]
  have hlb := monotone_decomp_lower_bound hdec
  simp only [hf'0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlb
  have hlen_take : ((boundaryFuncs f (alt f)).take (alt f - 1)).length = alt f - 1 := by
    rw [List.length_take]; simp [boundaryFuncs]
  rw [hlen_take] at hlb
  have hub : alt f - 1 ≤ alt f' := by
    obtain ⟨xs, hch, halt⟩ := alt_exists_chain f
    cases xs with
    | nil =>
        have : alt f = 0 := by simpa [chainAlt] using halt.symm
        omega
    | cons a as =>
        have hgen_sub : ∀ (u : Assignment n) (vs : List (Assignment n)),
            IsChain (u :: vs) →
            suffixAlt f u < alt f →
            chainAlt f' (u :: vs) = chainAlt f (u :: vs) := by
          intro u vs hcu hsu
          induction vs generalizing u with
          | nil => rfl
          | cons v ws ih =>
              have hle_uv := leVec_of_strictLeVec hcu.1
              have hsv : suffixAlt f v < alt f := lt_of_le_of_lt (suffixAlt_mono f hle_uv) hsu
              have hgu : gLast u = true := decide_eq_true hsu
              have hgv : gLast v = true := decide_eq_true hsv
              simp only [chainAlt, f', hgu, hgv, Bool.and_true]
              rw [ih v hcu.2 hsv]
              cases f u <;> cases f v <;> rfl
        have hsplit_chain : ∀ (u : Assignment n) (vs : List (Assignment n)),
            IsChain (u :: vs) → f u = false →
            chainAlt f (u :: vs) ≤ alt f' + 1 := by
          intro u vs hcu hu0
          induction vs generalizing u with
          | nil => simp [chainAlt]
          | cons v ws ih =>
              by_cases hfv : f v = true
              · have hgv_sa : suffixAlt f v < alt f := by
                  have hlt_sa : suffixAlt f v ≤ alt f := suffixAlt_mono f (zeroVec_leVec v)
                  have hne_sa : suffixAlt f v ≠ alt f := by
                    intro heq_sa
                    have hv_mod := suffixAlt_mod_two f v
                    have h0_mod : (alt f % 2 = 1) ↔ (f zeroVec != f oneVec) := suffixAlt_mod_two f zeroVec
                    rw [heq_sa, hfv] at hv_mod
                    rw [hf0] at h0_mod
                    cases hf1 : f oneVec <;> simp_all
                  omega
                have hrest := hgen_sub v ws hcu.2 hgv_sa
                have hle_alt : chainAlt f' (v :: ws) ≤ alt f' :=
                  chainAlt_le_alt f' (v :: ws) hcu.2
                have hch_step : chainAlt f (u :: v :: ws) = 1 + chainAlt f (v :: ws) := by
                  simp [chainAlt, hu0, hfv]
                rw [hch_step, ← hrest]
                omega
              · have hfv0 : f v = false := Bool.eq_false_iff.mpr hfv
                have ih' := ih v hcu.2 hfv0
                simp only [chainAlt, hu0, hfv0, bne_self_eq_false, Bool.false_eq_true,
                  ↓reduceIte, Nat.zero_add] at ih' ⊢
                exact ih'
        have hbd := hsplit_chain zeroVec (a :: as) hch hf0
        rw [halt] at hbd
        omega
  omega

/-- Evaluates the monotone decision list `(f_1, 0)(f_2, 1)...(f_k, 1)(1, 0)` from `Prop 3.1`. -/
def evalBoundaryMDL {n : Nat} (fs : List (Assignment n → Bool)) (x : Assignment n) : Bool :=
  match fs with
  | [] => false
  | [f₁] => f₁ x
  | f₁ :: f₂ :: rest =>
      if f₁ x then false else if f₂ x then true else evalBoundaryMDL rest x

/-- Evaluates the alternating DNF `(!f_1 && f_2) || (!f_3 && f_4) || ...` from `Prop 3.1`. -/
def evalBoundaryDNF {n : Nat} (fs : List (Assignment n → Bool)) (x : Assignment n) : Bool :=
  match fs with
  | [] => false
  | [f₁] => f₁ x
  | f₁ :: f₂ :: rest => (!f₁ x && f₂ x) || evalBoundaryDNF rest x

/-- Auxiliary CNF evaluator carrying the preceding even-indexed function `prev` from `Prop 3.1`. -/
def evalBoundaryCNFAux {n : Nat} (prev : Assignment n → Bool)
    (fs : List (Assignment n → Bool)) (x : Assignment n) : Bool :=
  match fs with
  | [] => prev x
  | [f₁] => (prev x || !f₁ x)
  | f₁ :: f₂ :: rest => (prev x || !f₁ x) && evalBoundaryCNFAux f₂ rest x

/-- Evaluates `(0 ∨ ¬f_1) ∧ (f_2 ∨ ¬f_3) ∧ ... ∧ (f_k ∨ ¬1)` from `Prop 3.1`. -/
def evalBoundaryCNF {n : Nat} (fs : List (Assignment n → Bool)) (x : Assignment n) : Bool :=
  evalBoundaryCNFAux (fun _ => false) fs x

private theorem isBoundaryChain_drop2 {n : Nat} {a b : Assignment n → Bool}
    {rest : List (Assignment n → Bool)} (hbc : IsBoundaryChain (a :: b :: rest)) :
    IsBoundaryChain rest := by
  refine ⟨fun g hg => hbc.1 g (by simp [hg]), fun i hi x hix => ?_⟩
  have h := hbc.2 (i + 2) (by simp at hi ⊢; omega) x
  simpa using h hix

private theorem evalBoundaryCNFAux_eq_of_true {n : Nat} (prev : Assignment n → Bool)
    (fs : List (Assignment n → Bool)) (hbc : IsBoundaryChain fs)
    (heven : fs.length % 2 = 0) (x : Assignment n)
    (hprev : prev x = true) (himp : ∀ g ∈ fs, prev x = true → g x = true) :
    evalBoundaryCNFAux prev fs x = true := by
  match fs with
  | [] => exact hprev
  | [f₁] => simp at heven
  | f₁ :: f₂ :: rest =>
      have hf2 : f₂ x = true := himp f₂ (by simp) hprev
      have hbc_rest : IsBoundaryChain rest := isBoundaryChain_drop2 hbc
      have himp_rest : ∀ g ∈ rest, f₂ x = true → g x = true := by
        intro g hg hf2x
        rcases List.mem_iff_getElem.mp hg with ⟨idx, hidx, rfl⟩
        exact isBoundaryChain_imp_of_le hbc (i := 1) (j := idx + 2)
          (by simp) (by simp; omega) (by omega) x hf2x
      simp only [evalBoundaryCNFAux, hprev, Bool.true_or, Bool.true_and]
      exact evalBoundaryCNFAux_eq_of_true f₂ rest hbc_rest (by simp at heven; omega) x hf2 himp_rest

private theorem evalBoundaryCNFAux_false_eq {n : Nat} (prev : Assignment n → Bool)
    (rs : List (Assignment n → Bool)) (x : Assignment n) (hprev : prev x = false) :
    evalBoundaryCNFAux prev rs x = evalBoundaryCNFAux (fun _ => false) rs x := by
  cases rs with
  | nil => exact hprev
  | cons f₁ rest => cases rest <;> simp [evalBoundaryCNFAux, hprev]

/-- **`Proposition 3.1` (Four-Way Boundary Chain Equivalence):**
For any even-length boundary chain `f_1 ⇒ f_2 ⇒ ... ⇒ f_k`, XOR, MDL, DNF, and CNF coincide. -/
theorem ajs23_prop3_1 {n : Nat} (fs : List (Assignment n → Bool))
    (hbc : IsBoundaryChain fs) (heven : fs.length % 2 = 0) (x : Assignment n) :
    evalXor fs x = evalBoundaryMDL fs x ∧
    evalBoundaryMDL fs x = evalBoundaryDNF fs x ∧
    evalBoundaryDNF fs x = evalBoundaryCNF fs x := by
  suffices h : ∀ (m : Nat) (gs : List (Assignment n → Bool)),
      gs.length = 2 * m → IsBoundaryChain gs →
      evalXor gs x = evalBoundaryMDL gs x ∧
      evalBoundaryMDL gs x = evalBoundaryDNF gs x ∧
      evalBoundaryDNF gs x = evalBoundaryCNF gs x by
    exact h (fs.length / 2) fs (by omega) hbc
  intro m gs hlen hgbc
  induction m generalizing gs with
  | zero =>
      cases gs with
      | nil => simp [evalXor, evalBoundaryMDL, evalBoundaryDNF, evalBoundaryCNF, evalBoundaryCNFAux]
      | cons _ _ => simp at hlen
  | succ m ih =>
      match gs with
      | [] => simp at hlen
      | [_] => simp at hlen; omega
      | f₁ :: f₂ :: rest =>
      have hbc_rest : IsBoundaryChain rest := isBoundaryChain_drop2 hgbc
      have hih := ih rest (by simp at hlen; omega) hbc_rest
      have hf12 : f₁ x = true → f₂ x = true := hgbc.2 0 (by simp) x
      have htail_imp : ∀ g ∈ rest, f₂ x = true → g x = true := by
        intro g hg hf2x
        rcases List.mem_iff_getElem.mp hg with ⟨idx, hidx, rfl⟩
        exact isBoundaryChain_imp_of_le hgbc (i := 1) (j := idx + 2)
          (by simp) (by simp; omega) (by omega) x hf2x
      have hrest_zero_of_f2 : f₂ x = true → evalBoundaryMDL rest x = false ∧
          evalBoundaryDNF rest x = false ∧ evalBoundaryCNFAux f₂ rest x = true := by
        intro hf2x
        have hlen_even : rest.length % 2 = 0 := by simp at hlen; omega
        have hall_true : ∀ g ∈ rest, g x = true := fun g hg => htail_imp g hg hf2x
        have hxor_f : evalXor rest x = false := by
          have hex : ∀ k (ls : List (Assignment n → Bool)),
              ls.length = 2 * k → (∀ g ∈ ls, g x = true) → evalXor ls x = false := by
            intro k
            induction k with
            | zero => intro ls' hkl _; cases ls' with | nil => rfl | cons _ _ => simp at hkl
            | succ k ihk =>
                intro ls' hkl ha
                match ls' with
                | [] => simp at hkl
                | [_] => simp at hkl; omega
                | a :: b :: rs =>
                    rw [evalXor_cons, evalXor_cons, ha a (by simp), ha b (by simp)]
                    simp [ihk rs (by simp at hkl; omega) (fun g hg => ha g (by simp [hg]))]
          exact hex (rest.length / 2) rest (by omega) hall_true
        have hc := evalBoundaryCNFAux_eq_of_true f₂ rest hbc_rest hlen_even x hf2x htail_imp
        have hmdl : evalBoundaryMDL rest x = false := by rw [← hih.1, hxor_f]
        exact ⟨hmdl, by rw [← hih.2.1, hmdl], hc⟩
      cases hf1v : f₁ x
      · cases hf2v : f₂ x
        · simp only [evalXor_cons, evalBoundaryMDL, evalBoundaryDNF, evalBoundaryCNF,
            evalBoundaryCNFAux, hf1v, hf2v, Bool.false_xor, Bool.false_eq_true, ↓reduceIte,
            Bool.not_false, Bool.and_false, Bool.false_or, Bool.or_true, Bool.true_and,
            evalBoundaryCNFAux_false_eq f₂ rest x hf2v]
          exact hih
        · obtain ⟨hmdl, hdnf, hcnf⟩ := hrest_zero_of_f2 hf2v
          have hxor_r : evalXor rest x = false := by rw [hih.1, hmdl]
          rw [evalXor_cons, evalXor_cons]
          simp [evalBoundaryMDL, evalBoundaryDNF, evalBoundaryCNF,
            evalBoundaryCNFAux, hf1v, hf2v, hxor_r, hdnf, hcnf]
      · have hf2v : f₂ x = true := hf12 hf1v
        obtain ⟨hmdl, hdnf, _⟩ := hrest_zero_of_f2 hf2v
        have hxor_r : evalXor rest x = false := by rw [hih.1, hmdl]
        rw [evalXor_cons, evalXor_cons]
        simp [evalBoundaryMDL, evalBoundaryDNF, evalBoundaryCNF,
          evalBoundaryCNFAux, hf1v, hf2v, hxor_r, hdnf]

/-- Explicit path chain from `zeroVec` through `x` to `oneVec` of maximal length `n + 1`. -/
private def pathThroughAux {n : Nat} (cur : Assignment n) :
    List (Fin n) → List (Assignment n)
  | [] => []
  | i :: is =>
      let nxt := Function.update cur i true
      nxt :: pathThroughAux nxt is

private theorem pathThroughAux_chain {n : Nat} (cur : Assignment n) (is : List (Fin n))
    (hcur : ∀ i ∈ is, cur i = false) (hnd : is.Nodup) :
    IsChain (cur :: pathThroughAux cur is) := by
  induction is generalizing cur with
  | nil => trivial
  | cons i rest ih =>
      simp only [pathThroughAux]
      have hcur_i : cur i = false := hcur i List.mem_cons_self
      have hne_nd : i ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hlt : strictLeVec cur (Function.update cur i true) = true := by
        apply strictLeVec_of_le_ne
        · rw [leVec_iff]
          intro j hj
          by_cases hij : j = i
          · subst hij; simp [Function.update]
          · simp [Function.update, hij, hj]
        · intro heq
          have := congrFun heq i
          simp [Function.update, hcur_i] at this
      refine ⟨hlt, ih (Function.update cur i true) ?_ hnd_rest⟩
      intro j hj
      have hji : j ≠ i := fun h => hne_nd (h ▸ hj)
      simp [Function.update, hji, hcur j (List.mem_cons_of_mem i hj)]

private theorem pathThroughAux_end {n : Nat} (cur : Assignment n) (is : List (Fin n)) :
    ∀ j : Fin n,
      (cur :: pathThroughAux cur is).getLast (List.cons_ne_nil _ _) j =
        if j ∈ is then true else cur j := by
  induction is generalizing cur with
  | nil => intro j; simp [pathThroughAux]
  | cons i rest ih =>
      intro j
      simp only [pathThroughAux]
      have hlast : (cur :: Function.update cur i true :: pathThroughAux (Function.update cur i true) rest).getLast
          (List.cons_ne_nil _ _) =
          (Function.update cur i true :: pathThroughAux (Function.update cur i true) rest).getLast
            (List.cons_ne_nil _ _) := rfl
      rw [hlast, ih (Function.update cur i true) j]
      by_cases hji : j = i
      · subst hji
        by_cases hjr : j ∈ rest <;> simp [hjr, Function.update]
      · simp [hji, Function.update]

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun a => !p a)).length = l.length
  | [] => rfl
  | a :: as => by
      have ih := length_filter_add_not p as
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp [List.length_cons] <;> omega

/-- Extends any `x : Assignment n` to a maximal-length chain `zeroVec :: xs` containing `x`. -/
private theorem exists_maximal_chain_through {n : Nat} (x : Assignment n) :
    ∃ xs : List (Assignment n),
      IsChain (zeroVec :: xs) ∧ xs.length = n ∧ x ∈ (zeroVec :: xs) := by
  let S0 := (List.finRange n).filter (fun i => x i)
  let S1 := (List.finRange n).filter (fun i => !x i)
  have hS0_nd : S0.Nodup := (List.nodup_finRange n).filter _
  have hS1_nd : S1.Nodup := (List.nodup_finRange n).filter _
  let xs0 := pathThroughAux zeroVec S0
  have hch0 := pathThroughAux_chain zeroVec S0 (fun _ _ => rfl) hS0_nd
  have hx_eq : (zeroVec :: xs0).getLast (List.cons_ne_nil _ _) = x := by
    funext j
    rw [pathThroughAux_end zeroVec S0 j]
    simp only [S0, List.mem_filter, List.mem_finRange, true_and, zeroVec]
    cases x j <;> simp
  let xs1 := pathThroughAux x S1
  have hx1_cur : ∀ i ∈ S1, x i = false := by
    intro i hi
    simp only [S1, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true'] at hi
    exact hi
  have hch1 := pathThroughAux_chain x S1 hx1_cur hS1_nd
  have hxs_len : ∀ (c : Assignment n) (is : List (Fin n)), (pathThroughAux c is).length = is.length := by
    intro c is; induction is generalizing c with | nil => rfl | cons _ _ ih => simp [pathThroughAux, ih]
  have hS_sum : S0.length + S1.length = n := by
    have := length_filter_add_not (fun i => x i) (List.finRange n)
    simpa [S0, S1, List.length_finRange] using this
  have hx_in0 : x ∈ zeroVec :: xs0 := by
    rw [← hx_eq]
    exact List.getLast_mem (List.cons_ne_nil _ _)
  have hch_all : IsChain (zeroVec :: (xs0 ++ xs1)) := by
    have happend : ∀ (a : Assignment n) (as bs : List (Assignment n)),
        IsChain (a :: as) →
        IsChain ((a :: as).getLast (List.cons_ne_nil _ _) :: bs) →
        IsChain (a :: (as ++ bs)) := by
      intro a as bs ha hb
      induction as generalizing a with
      | nil => exact hb
      | cons c cs ihc =>
          have hlast : (a :: c :: cs).getLast (List.cons_ne_nil _ _) =
              (c :: cs).getLast (List.cons_ne_nil _ _) := rfl
          rw [hlast] at hb
          exact ⟨ha.1, ihc c ha.2 hb⟩
    apply happend zeroVec xs0 xs1 hch0
    rw [hx_eq]
    exact hch1
  have hx_in_all : x ∈ zeroVec :: (xs0 ++ xs1) := by
    rw [show zeroVec :: (xs0 ++ xs1) = (zeroVec :: xs0) ++ xs1 from rfl]
    exact List.mem_append_left xs1 hx_in0
  exact ⟨xs0 ++ xs1, hch_all, by rw [List.length_append, hxs_len, hxs_len]; exact hS_sum, hx_in_all⟩

private theorem edgeFlips_pos_of_idx {n : Nat} :
    ∀ (gs : List (Assignment n → Bool)) {j : Nat} (hj : j < gs.length)
      {u v : Assignment n}, gs[j] u = false → gs[j] v = true → 1 ≤ edgeFlips gs u v
  | g :: _, 0, _, _, _, hu, hv => by
      simp only [List.getElem_cons_zero] at hu hv
      simp [edgeFlips, hu, hv]
  | g :: gs, j + 1, hj, u, v, hu, hv => by
      simp only [List.getElem_cons_succ] at hu hv
      have ih := edgeFlips_pos_of_idx gs (by simp at hj; omega) hu hv
      dsimp only [edgeFlips] at ih ⊢
      simp only [List.filter_cons]
      cases hg : (!g u && g v)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, List.length_cons]; omega

private theorem edgeFlips_ge_two {n : Nat} :
    ∀ (fs : List (Assignment n → Bool)) {i₁ i₂ : Nat}
      (hi₁ : i₁ < fs.length) (hi₂ : i₂ < fs.length), i₁ < i₂ →
      ∀ {u v : Assignment n}, fs[i₁] u = false → fs[i₁] v = true →
      fs[i₂] u = false → fs[i₂] v = true → 2 ≤ edgeFlips fs u v
  | [], _, _, hi₁, _, _, _, _, _, _, _, _ => by simp at hi₁
  | g :: gs, 0, i₂ + 1, _, hi₂, _, u, v, h1u, h1v, h2u, h2v => by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1u h1v h2u h2v
      have hsub := edgeFlips_pos_of_idx gs (by simp at hi₂; omega) h2u h2v
      dsimp only [edgeFlips] at hsub
      simp only [edgeFlips, List.filter_cons, h1u, h1v, Bool.not_false, Bool.and_true,
        ↓reduceIte, List.length_cons]
      omega
  | g :: gs, i₁ + 1, i₂ + 1, hi₁, hi₂, hlt, u, v, h1u, h1v, h2u, h2v => by
      have ih := edgeFlips_ge_two gs (i₁ := i₁) (i₂ := i₂) (by simp at hi₁; omega)
        (by simp at hi₂; omega) (by omega) h1u h1v h2u h2v
      dsimp only [edgeFlips] at ih
      simp only [edgeFlips, List.filter_cons]
      cases hg : (!g u && g v)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, List.length_cons]; omega
  | _ :: _, _ + 1, 0, _, _, hlt, _, _, _, _, _, _ => by omega
  | _ :: _, 0, 0, _, _, hlt, _, _, _, _, _, _ => by omega

/-- Adjacent pair relation inside a list. -/
private def AdjacentPair {α : Type} : List α → α → α → Prop
  | a :: b :: rest, u, v => (a = u ∧ b = v) ∨ AdjacentPair (b :: rest) u v
  | _, _, _ => False

private theorem chainAlt_double_flip_le {n : Nat} (fs : List (Assignment n → Bool))
    (hmono : ∀ g ∈ fs, IsMonotoneFn g) :
    ∀ (a : Assignment n) (rest : List (Assignment n)),
      IsChain (a :: rest) →
      (∃ u v, AdjacentPair (a :: rest) u v ∧ 2 ≤ edgeFlips fs u v) →
      chainAlt (evalXor fs) (a :: rest) + 2 ≤ (fs.filter (fun g => !g a)).length := by
  intro a rest hch hex
  induction rest generalizing a with
  | nil =>
      rcases hex with ⟨u, v, hadj, _⟩
      exact absurd hadj (by simp [AdjacentPair])
  | cons b ws ih =>
      obtain ⟨hlen_step, hxor_step⟩ := edgeFlips_step fs hmono (leVec_of_strictLeVec hch.1)
      have hstep_val : (if evalXor fs a != evalXor fs b then 1 else 0) = edgeFlips fs a b % 2 := by
        rw [hxor_step]
        by_cases hp : edgeFlips fs a b % 2 = 1 <;> simp [hp]; omega
      dsimp only [chainAlt]
      rw [hstep_val]
      rcases hex with ⟨u, v, hadj, hge2⟩
      have hbase_rem : chainAlt (evalXor fs) (b :: ws) ≤ (fs.filter (fun g => !g b)).length :=
        evalXor_chainAlt_le fs hmono (b :: ws) hch.2
      rcases hadj with ⟨rfl, rfl⟩ | hadj'
      · omega
      · have ih' := ih b hch.2 ⟨u, v, hadj', hge2⟩
        omega

private theorem exists_adjacent_pred_of_mem {α : Type} :
    ∀ (a : α) (xs : List α) (x : α), x ∈ a :: xs → x ≠ a →
      ∃ y : α, AdjacentPair (a :: xs) y x
  | a, [], x, hx, hne => by simp at hx; exact absurd hx hne
  | a, b :: rest, x, hx, hne => by
      rcases List.mem_cons.mp hx with rfl | hb
      · exact absurd rfl hne
      · by_cases hxb : x = b
        · subst hxb; exact ⟨a, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨y, hy⟩ := exists_adjacent_pred_of_mem b rest x hb hxb
          exact ⟨y, Or.inr hy⟩

private theorem adjPair_leVec {n : Nat} :
    ∀ (xs : List (Assignment n)), IsChain xs →
      ∀ u v : Assignment n, AdjacentPair xs u v → strictLeVec u v = true
  | _ :: _ :: _, hch, _, _, Or.inl ⟨rfl, rfl⟩ => hch.1
  | _ :: b :: rest, hch, u, v, Or.inr h => adjPair_leVec (b :: rest) hch.2 u v h

private theorem exists_min_wtVec {n : Nat} (P : Assignment n → Prop) (hex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → wtVec x ≤ wtVec y := by
  have aux : ∀ m : Nat, (∃ x, P x ∧ wtVec x ≤ m) →
      ∃ x, P x ∧ ∀ y, P y → wtVec x ≤ wtVec y := by
    intro m hm
    induction m with
    | zero => obtain ⟨x, hx, _⟩ := hm; exact ⟨x, hx, fun _ _ => by omega⟩
    | succ m ih =>
        by_cases hlt : ∃ x, P x ∧ wtVec x ≤ m
        · exact ih hlt
        · obtain ⟨x, hx, _⟩ := hm
          refine ⟨x, hx, fun y hy => ?_⟩
          by_contra hlt_yx; apply hlt; exact ⟨y, hy, by omega⟩
  obtain ⟨x, hx⟩ := hex
  exact aux (wtVec x) ⟨x, hx, Nat.le_refl _⟩

private theorem prop3_2_zero_case {n : Nat} (f : Assignment n → Bool) (_hf0 : f zeroVec = false)
    (hunif : ∀ xs : List (Assignment n),
      IsChain (zeroVec :: xs) → xs.length = n → chainAlt f (zeroVec :: xs) = alt f)
    {fs fs' : List (Assignment n → Bool)}
    (hbc : IsBoundaryChain fs) (hdec : IsMonotoneDecomp f fs) (hlen : fs.length = alt f)
    (hbc' : IsBoundaryChain fs') (hdec' : IsMonotoneDecomp f fs') (hlen' : fs'.length = alt f) :
    ∀ (i : Nat) (hi : i < fs.length) (hi' : i < fs'.length) (x : Assignment n),
      fs[i] x = fs'[i] x := by
  have hzero_all : ∀ (gs : List (Assignment n → Bool)),
      (∀ g ∈ gs, IsMonotoneFn g) → (∀ x, evalXor gs x = f x) → gs.length = alt f →
      ∀ g ∈ gs, g zeroVec = false := by
    intro gs hm hxf hgl g hg
    obtain ⟨xs, hch, halt⟩ := alt_exists_chain f
    have hbd := evalXor_chainAlt_le gs hm (zeroVec :: xs) hch
    have hceq : chainAlt (evalXor gs) (zeroVec :: xs) = chainAlt f (zeroVec :: xs) := by
      clear hbd hch halt
      induction (zeroVec :: xs) with
      | nil => rfl
      | cons a rs ih =>
          cases rs with | nil => rfl | cons _ _ => simp only [chainAlt, hxf a, hxf _] at ih ⊢; rw [ih]
    rw [hceq, halt, ← hgl] at hbd
    have hfl := List.length_filter_le (fun h : Assignment n → Bool => !h zeroVec) gs
    by_contra hgt
    have hg_true : g zeroVec = true := Bool.eq_true_of_not_eq_false hgt
    have hlt_f : (gs.filter (fun h => !h zeroVec)).length < gs.length :=
      length_filter_lt_of_false (fun h => !h zeroVec) gs g hg (by simp [hg_true])
    dsimp only at hbd
    omega
  have hfs0 : ∀ (j : Nat) (hj : j < fs.length), fs[j] zeroVec = false :=
    fun j hj => hzero_all fs hbc.1 hdec.2 hlen fs[j] (List.getElem_mem hj)
  have hfs0' : ∀ (j : Nat) (hj : j < fs'.length), fs'[j] zeroVec = false :=
    fun j hj => hzero_all fs' hbc'.1 hdec'.2 hlen' fs'[j] (List.getElem_mem hj)
  suffices hdown : ∀ (i : Nat) (hi_alt : i < alt f),
      (∀ (j : Nat) (hj : j < fs.length) (hj' : j < fs'.length), i < j →
        ∀ x, fs[j] x = fs'[j] x) →
      ∀ x, (fs[i]'(by rw [hlen]; exact hi_alt)) x = (fs'[i]'(by rw [hlen']; exact hi_alt)) x by
    intro i hi hi' x
    have hrec : ∀ (r : Nat) (k : Nat), k + r = alt f →
        ∀ (j : Nat) (hj : j < fs.length) (hj' : j < fs'.length),
          k ≤ j → ∀ z, fs[j] z = fs'[j] z := by
      intro r
      induction r with
      | zero => intro k hk j hj _ hkj; omega
      | succ r ih =>
          intro k hk j hj hj' hkj z
          by_cases heq : j = k
          · subst heq
            exact hdown j (by omega)
              (fun m hm hm' hjm w => ih (j + 1) (by omega) m hm hm' (by omega) w) z
          · exact ih (k + 1) (by omega) j hj hj' (by omega) z
    exact hrec (alt f - i) i (by omega) i hi hi' (le_refl i) x
  intro i hi hhi
  by_contra hneq
  have hex_diff : ∃ z, (fs[i]'(by omega)) z ≠ (fs'[i]'(by omega)) z := by
    by_contra hno; rw [not_exists] at hno; exact hneq (fun z => by by_contra hd; exact hno z hd)
  obtain ⟨x, hx_diff, hx_min⟩ := exists_min_wtVec (fun z => (fs[i]'(by omega)) z ≠ (fs'[i]'(by omega)) z) hex_diff
  have hx0 : x ≠ zeroVec := by
    intro heq; subst heq; rw [hfs0 i (by omega), hfs0' i (by omega)] at hx_diff; exact hx_diff rfl
  obtain ⟨xs, hch, hxs_len, hx_mem⟩ := exists_maximal_chain_through x
  obtain ⟨y, hyx⟩ := exists_adjacent_pred_of_mem zeroVec xs x hx_mem hx0
  have hyx_lt : strictLeVec y x = true := adjPair_leVec (zeroVec :: xs) hch y x hyx
  have hyx_le : leVec y x = true := leVec_of_strictLeVec hyx_lt
  have hy_wt : wtVec y < wtVec x := strictLeVec_wt_lt hyx_lt
  have hy_eq : (fs[i]'(by omega)) y = (fs'[i]'(by omega)) y := by
    by_contra hne_y; have := hx_min y hne_y; omega
  have hcontra : ∀ (ga gb : List (Assignment n → Bool))
      (hbcA : IsBoundaryChain ga) (hdecA : IsMonotoneDecomp f ga) (hlenA : ga.length = alt f)
      (hbcB : IsBoundaryChain gb) (hdecB : IsMonotoneDecomp f gb) (hlenB : gb.length = alt f),
      (∀ (j : Nat) (hj : j < ga.length) (hj' : j < gb.length), i < j → ∀ z, ga[j] z = gb[j] z) →
      (ga[i]'(by omega)) y = (gb[i]'(by omega)) y →
      (ga[i]'(by omega)) x = true → (gb[i]'(by omega)) x = false → False := by
    intro ga gb hbcA hdecA hlenA hbcB hdecB hlenB htail heq_y hAx hBx
    have hBy : (gb[i]'(by omega)) y = false := by
      cases hbyv : (gb[i]'(by omega)) y with
      | false => rfl
      | true =>
          have := hbcB.1 _ (List.getElem_mem (by omega)) y x hyx_le hbyv
          rw [this] at hBx; cases hBx
    have hAy : (ga[i]'(by omega)) y = false := heq_y.trans hBy
    have hdrop_eq : evalXor (ga.drop (i + 1)) x = evalXor (gb.drop (i + 1)) x := by
      have aux : ∀ (m : Nat), m ≤ ga.length → m ≤ gb.length → i < m →
          evalXor (ga.drop m) x = evalXor (gb.drop m) x := by
        intro m
        induction hlen_rem : (alt f - m) generalizing m with
        | zero =>
            intro _ _ _
            rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
        | succ r ih =>
            intro _ _ him
            have hm_ltA : m < ga.length := by omega
            have hm_ltB : m < gb.length := by omega
            rw [List.drop_eq_getElem_cons hm_ltA, List.drop_eq_getElem_cons hm_ltB,
              evalXor_cons, evalXor_cons, htail m hm_ltA hm_ltB (by omega) x,
              ih (m + 1) (by omega) (by omega) (by omega) (by omega)]
      exact aux (i + 1) (by omega) (by omega) (by omega)
    have htake_eq : evalXor (ga.take (i + 1)) x = evalXor (gb.take (i + 1)) x := by
      have hfull := (hdecA.2 x).trans (hdecB.2 x).symm
      conv_lhs at hfull => rw [← List.take_append_drop (i + 1) ga, evalXor_append, hdrop_eq]
      conv_rhs at hfull => rw [← List.take_append_drop (i + 1) gb, evalXor_append]
      cases he1 : evalXor (ga.take (i + 1)) x <;>
        cases he2 : evalXor (gb.take (i + 1)) x <;>
        cases he3 : evalXor (gb.drop (i + 1)) x <;> simp_all
    have hB_take : evalXor (gb.take (i + 1)) x = false := by
      apply evalXor_eq_false_of_all_false
      intro g hg
      rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
      have hj_len : j < min (i + 1) gb.length := by simpa [List.length_take] using hj
      rw [List.getElem_take]
      by_contra hjt
      have hjt' : gb[j] x = true := Bool.eq_true_of_not_eq_false hjt
      have hi_t := isBoundaryChain_imp_of_le hbcB (i := j) (j := i)
        (by rw [hlenB]; omega) (by rw [hlenB]; omega) (by omega) x hjt'
      rw [hi_t] at hBx; cases hBx
    rw [hB_take] at htake_eq
    have hi_pos : 0 < i := by
      by_contra hi0
      have hi_z : i = 0 := by omega
      subst hi_z
      have htake1 : ga.take 1 = [ga[0]'(by rw [hlenA]; exact hi)] := by
        cases ga with
        | nil => simp at hlenA; omega
        | cons _ _ => simp
      rw [htake1, evalXor_cons, evalXor_nil, Bool.xor_false, hAx] at htake_eq
      simp at htake_eq
    have hA_prev_x : (ga[i - 1]'(by rw [hlenA]; omega)) x = true := by
      have hex_lt : ∃ (j : Nat) (hj : j < ga.length), j < i ∧ ga[j] x = true := by
        by_contra hno
        have htake_eq_i : ga.take (i + 1) = ga.take i ++ [ga[i]'(by rw [hlenA]; omega)] :=
          List.take_succ_eq_append_getElem (by rw [hlenA]; omega)
        have hprefix0 : evalXor (ga.take i) x = false := by
          apply evalXor_eq_false_of_all_false
          intro g hg
          rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
          have hj_len : j < min i ga.length := by simpa [List.length_take] using hj
          rw [List.getElem_take]
          by_contra hgt
          exact hno ⟨j, by rw [hlenA]; omega, by omega, Bool.eq_true_of_not_eq_false hgt⟩
        rw [htake_eq_i, evalXor_append, hprefix0, evalXor_cons, evalXor_nil, Bool.xor_false,
          hAx] at htake_eq
        simp at htake_eq
      obtain ⟨j, hj, hji, hjx⟩ := hex_lt
      exact isBoundaryChain_imp_of_le hbcA hj (by rw [hlenA]; omega) (by omega) x hjx
    have hA_prev_y : (ga[i - 1]'(by omega)) y = false := by
      by_contra hgt
      have hty : (ga[i - 1]'(by omega)) y = true := Bool.eq_true_of_not_eq_false hgt
      have := isBoundaryChain_imp_of_le hbcA (i := i - 1) (j := i) (by omega) (by omega) (by omega) y hty
      rw [hAy] at this; cases this
    have h2 : 2 ≤ edgeFlips ga y x :=
      edgeFlips_ge_two ga (by omega) (by omega) (by omega) hA_prev_y hA_prev_x hAy hAx
    have hch_bd := chainAlt_double_flip_le ga hbcA.1 zeroVec xs hch ⟨y, x, hyx, h2⟩
    have hfx : ∀ xs' : List (Assignment n), chainAlt (evalXor ga) xs' = chainAlt f xs' := by
      intro xs'
      induction xs' with
      | nil => rfl
      | cons a rs ih =>
          cases rs with
          | nil => rfl
          | cons _ _ => simp only [chainAlt, hdecA.2 a, hdecA.2 _] at ih ⊢; rw [ih]
    rw [hfx (zeroVec :: xs), hunif xs hch hxs_len] at hch_bd
    have hfl := List.length_filter_le (fun g : Assignment n → Bool => !g zeroVec) ga
    omega
  cases hfx_val : (fs[i]'(by omega)) x with
  | true =>
      have hfx_val' : (fs'[i]'(by omega)) x = false := by
        cases h : (fs'[i]'(by omega)) x <;> first | rfl | exact absurd (hfx_val.trans h.symm) hx_diff
      exact hcontra fs fs' hbc hdec hlen hbc' hdec' hlen' hhi hy_eq hfx_val hfx_val'
  | false =>
      have hfx_val' : (fs'[i]'(by omega)) x = true := by
        cases h : (fs'[i]'(by omega)) x <;> first | exact absurd (hfx_val.trans h.symm) hx_diff | rfl
      exact hcontra fs' fs hbc' hdec' hlen' hbc hdec hlen
        (fun j hj hj' hjt z => (hhi j hj' hj hjt z).symm) hy_eq.symm hfx_val' hfx_val

/-- **`Proposition 3.2` (Uniqueness for Uniform Maximal-Chain Alternation):**
If `f` has the same alternation `alt f` on every maximal-length chain `zeroVec :: xs` of length
`n + 1`, then any two optimal boundary decompositions of `f` are pointwise identical. -/
theorem ajs23_prop3_2 {n : Nat} (f : Assignment n → Bool)
    (hunif : ∀ xs : List (Assignment n),
      IsChain (zeroVec :: xs) → xs.length = n → chainAlt f (zeroVec :: xs) = alt f)
    {fs fs' : List (Assignment n → Bool)}
    (hbc : IsBoundaryChain fs) (hdec : IsMonotoneDecomp f fs)
    (hlen : fs.length = alt f + (if f zeroVec then 1 else 0))
    (hbc' : IsBoundaryChain fs') (hdec' : IsMonotoneDecomp f fs')
    (hlen' : fs'.length = alt f + (if f zeroVec then 1 else 0)) :
    fs.length = fs'.length ∧
    ∀ (i : Nat) (hi : i < fs.length) (hi' : i < fs'.length) (x : Assignment n),
      fs[i] x = fs'[i] x := by
  refine ⟨hlen.trans hlen'.symm, ?_⟩
  cases hf0 : f zeroVec with
  | false =>
      simp only [hf0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen hlen'
      exact prop3_2_zero_case f hf0 hunif hbc hdec hlen hbc' hdec' hlen'
  | true =>
      simp only [hf0, ↓reduceIte] at hlen hlen'
      have last_true : ∀ (gs : List (Assignment n → Bool)),
          IsBoundaryChain gs → IsMonotoneDecomp f gs → ∀ (hlenG : gs.length = alt f + 1),
          ∀ x, (gs[alt f]'(by omega)) x = true := by
        intro gs hbcG hdecG hlenG x
        obtain ⟨xs, hch, halt⟩ := alt_exists_chain f
        have hbd := evalXor_chainAlt_le gs hbcG.1 (zeroVec :: xs) hch
        have hceq : chainAlt (evalXor gs) (zeroVec :: xs) = chainAlt f (zeroVec :: xs) := by
          clear hbd hch halt
          induction (zeroVec :: xs) with
          | nil => rfl
          | cons a rs ih =>
              cases rs with
              | nil => rfl
              | cons _ _ => simp only [chainAlt, hdecG.2 a, hdecG.2 _] at ih ⊢; rw [ih]
        rw [hceq, halt] at hbd
        have hzero_ne : ∃ g ∈ gs, g zeroVec = true := by
          by_contra hno; rw [not_exists] at hno
          have hz := evalXor_eq_false_of_all_false gs zeroVec
            (fun g hg => Bool.eq_false_iff.mpr fun hgt => hno g ⟨hg, hgt⟩)
          rw [hdecG.2, hf0] at hz; cases hz
        have hlast0 : (gs[alt f]'(by omega)) zeroVec = true := by
          by_contra hno
          have hlast_f : (gs[alt f]'(by omega)) zeroVec = false := Bool.eq_false_iff.mpr hno
          obtain ⟨g₀, hg₀, hg0t⟩ := hzero_ne
          rcases List.mem_iff_getElem.mp hg₀ with ⟨j, hj, rfl⟩
          have := isBoundaryChain_imp_of_le hbcG (i := j) (j := alt f) hj
            (by rw [hlenG]; omega) (by rw [hlenG] at hj; omega) zeroVec hg0t
          rw [hlast_f] at this; cases this
        exact hbcG.1 _ (List.getElem_mem _) zeroVec x (zeroVec_leVec x) hlast0
      have split_prefix : ∀ (gs : List (Assignment n → Bool)),
          IsBoundaryChain gs → IsMonotoneDecomp f gs → gs.length = alt f + 1 →
          IsBoundaryChain (gs.take (alt f)) ∧
          IsMonotoneDecomp (fun x => !f x) (gs.take (alt f)) ∧
          (gs.take (alt f)).length = alt (fun x => !f x) := by
        intro gs hbcG hdecG hlenG
        have heq_split : gs = gs.take (alt f) ++ [gs[alt f]'(by omega)] := by
          have := List.take_append_drop (alt f) gs
          have hdrop : gs.drop (alt f) = [gs[alt f]'(by omega)] := by
            rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
          rw [hdrop] at this; exact this.symm
        refine ⟨⟨fun g hg => hbcG.1 g (List.mem_of_mem_take hg), fun i hi x hix => ?_⟩,
          ⟨fun g hg => hbcG.1 g (List.mem_of_mem_take hg), ?_⟩, ?_⟩
        · simp only [List.length_take, hlenG] at hi
          have hi1 : i + 1 < alt f := by omega
          have hi0 : i < alt f := by omega
          simpa [List.getElem_take] using hbcG.2 i (by omega) x (by simpa [List.getElem_take] using hix)
        · intro x
          have hx := hdecG.2 x
          conv_lhs at hx => rw [heq_split, evalXor_append, evalXor_cons, evalXor_nil, Bool.xor_false]
          rw [last_true gs hbcG hdecG hlenG x] at hx
          cases he : evalXor (gs.take (alt f)) x <;> cases hfx : f x <;>
            (simp only [he, hfx] at hx ⊢; revert hx; decide)
        · rw [List.length_take, hlenG, alt_not]; omega
      obtain ⟨hp1, hd1, hl1⟩ := split_prefix fs hbc hdec hlen
      obtain ⟨hp2, hd2, hl2⟩ := split_prefix fs' hbc' hdec' hlen'
      have hunif_not : ∀ xs : List (Assignment n),
          IsChain (zeroVec :: xs) → xs.length = n →
          chainAlt (fun z => !f z) (zeroVec :: xs) = alt (fun z => !f z) := by
        intro xs hch hxs
        rw [alt_not]
        have hch_eq : ∀ ys : List (Assignment n), chainAlt (fun z => !f z) ys = chainAlt f ys := by
          intro ys
          induction ys with
          | nil => rfl
          | cons a rs ih =>
              cases rs with | nil => rfl | cons b bs =>
                dsimp only [chainAlt] at ih ⊢
                have hb : ((!f a) != (!f b)) = (f a != f b) := by cases f a <;> cases f b <;> rfl
                rw [hb, ih]
        rw [hch_eq]; exact hunif xs hch hxs
      have hnot0 : (fun z => !f z) zeroVec = false := by simp [hf0]
      have hpref_eq := prop3_2_zero_case (fun z => !f z) hnot0 hunif_not hp1 hd1 hl1 hp2 hd2 hl2
      intro i hi hi' x
      by_cases hil : i < alt f
      · have h1 := hpref_eq i (by rw [hl1, alt_not]; exact hil) (by rw [hl2, alt_not]; exact hil) x
        simpa [List.getElem_take] using h1
      · have hi_last : i = alt f := by omega
        subst hi_last
        rw [last_true fs hbc hdec hlen x, last_true fs' hbc' hdec' hlen' x]

end MonotoneDecompositions

/-! ## Section 3: Monotone Decision Trees, Decision Lists, NMDTs, & RMDTs (`Lemma 6.1`) -/

section MonotoneDecisionModels

/-- Adaptive monotone decision tree (`MDT`) querying functions `Assignment n → Bool`. -/
inductive MDT (n : Nat) : Type where
  | leaf (val : Bool) : MDT n
  | branch (q : Assignment n → Bool) (lo hi : MDT n) : MDT n

namespace MDT

/-- Evaluates an `MDT` on input `x`. -/
def eval {n : Nat} : MDT n → Assignment n → Bool
  | .leaf val, _ => val
  | .branch q lo hi, x => if q x then hi.eval x else lo.eval x

/-- Height (maximum number of internal queries on any root-to-leaf path). -/
def height {n : Nat} : MDT n → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.height hi.height

/-- Number of leaves in an `MDT`. -/
def leafCount {n : Nat} : MDT n → Nat
  | .leaf _ => 1
  | .branch _ lo hi => lo.leafCount + hi.leafCount

/-- Every internal query function in `t` satisfies `P`. -/
def AllQueries {n : Nat} (P : (Assignment n → Bool) → Prop) : MDT n → Prop
  | .leaf _ => True
  | .branch q lo hi => P q ∧ lo.AllQueries P ∧ hi.AllQueries P

/-- Predicate expressing that every internal query in `t` is monotone. -/
def IsMonotone {n : Nat} (t : MDT n) : Prop :=
  t.AllQueries IsMonotoneFn

/-- Leaf-count upper bound `leafCount ≤ 2 ^ height`. -/
theorem leafCount_le_pow_height {n : Nat} : ∀ t : MDT n, t.leafCount ≤ 2 ^ t.height
  | .leaf _ => by simp [leafCount, height]
  | .branch _ lo hi => by
      have h1 := leafCount_le_pow_height lo
      have h2 := leafCount_le_pow_height hi
      have hp1 : 2 ^ lo.height ≤ 2 ^ max lo.height hi.height :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hp2 : 2 ^ hi.height ≤ 2 ^ max lo.height hi.height :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      simp only [leafCount, height, Nat.pow_add, Nat.pow_one]
      omega

/-- Every `MDT` has at least one leaf. -/
theorem one_le_leafCount {n : Nat} : ∀ t : MDT n, 1 ≤ t.leafCount
  | .leaf _ => le_refl 1
  | .branch _ lo hi => by
      have h1 := one_le_leafCount lo
      have h2 := one_le_leafCount hi
      simp only [leafCount]; omega

end MDT

/-- Embeds a standard `QueryDT n Bool` into `MDT n` via coordinate projections. -/
def queryDT_to_MDT {n : Nat} : QueryDT n Bool → MDT n
  | .leaf v => .leaf v
  | .branch i next => .branch (fun x => x i) (queryDT_to_MDT (next false)) (queryDT_to_MDT (next true))

/-- `queryDT_to_MDT` produces a valid monotone decision tree. -/
theorem queryDT_to_MDT_isMonotone {n : Nat} : ∀ t : QueryDT n Bool, (queryDT_to_MDT t).IsMonotone
  | .leaf _ => trivial
  | .branch i next =>
      ⟨isMonotoneFn_proj i, queryDT_to_MDT_isMonotone (next false),
        queryDT_to_MDT_isMonotone (next true)⟩

/-- `queryDT_to_MDT` preserves exact evaluation `QueryDT.eval`. -/
theorem queryDT_to_MDT_eval {n : Nat} :
    ∀ (t : QueryDT n Bool) (x : Assignment n), (queryDT_to_MDT t).eval x = t.eval x
  | .leaf _, _ => rfl
  | .branch i next, x => by
      simp only [queryDT_to_MDT, MDT.eval, PNP.QueryTFNP.QueryDT.eval]
      cases hxi : x i
      · simp [queryDT_to_MDT_eval (next false) x]
      · simp [queryDT_to_MDT_eval (next true) x]

/-- `queryDT_to_MDT` preserves depth `height ≤ dtDepth t`. -/
theorem queryDT_to_MDT_height {n : Nat} :
    ∀ t : QueryDT n Bool, (queryDT_to_MDT t).height ≤ dtDepth t
  | .leaf _ => le_refl 0
  | .branch _ next => by
      have h0 := queryDT_to_MDT_height (next false)
      have h1 := queryDT_to_MDT_height (next true)
      simp only [queryDT_to_MDT, MDT.height, dtDepth]
      have : max (queryDT_to_MDT (next false)).height (queryDT_to_MDT (next true)).height ≤
          max (dtDepth (next false)) (dtDepth (next true)) :=
        max_le_max h0 h1
      omega

/-- Explicit non-adaptive monotone decision tree querying a fixed query schedule on all paths. -/
structure NonAdaptiveMDT (n : Nat) : Type where
  -- Fixed sequence of queries evaluated simultaneously before leaf lookup.
  queries : List (Assignment n → Bool)
  -- Leaf table mapping the vector of query answers to a Boolean output.
  combine : List Bool → Bool

namespace NonAdaptiveMDT

/-- Evaluates a non-adaptive decision tree on `x`. -/
def eval {n : Nat} (t : NonAdaptiveMDT n) (x : Assignment n) : Bool :=
  t.combine (t.queries.map fun q => q x)

/-- Converts a `NonAdaptiveMDT` into an adaptive `MDT` with `height = t.queries.length`. -/
private def toMDTAux {n : Nat} : List (Assignment n → Bool) → (List Bool → Bool) → MDT n
  | [], cb => .leaf (cb [])
  | q :: qs, cb =>
      .branch q (toMDTAux qs fun bs => cb (false :: bs)) (toMDTAux qs fun bs => cb (true :: bs))

/-- Adaptive `MDT` induced by `t : NonAdaptiveMDT n`. -/
def toMDT {n : Nat} (t : NonAdaptiveMDT n) : MDT n :=
  toMDTAux t.queries t.combine

/-- Height of `t.toMDT` equals `t.queries.length`. -/
theorem toMDT_height {n : Nat} (t : NonAdaptiveMDT n) : t.toMDT.height = t.queries.length := by
  dsimp only [toMDT]
  suffices h : ∀ (qs : List (Assignment n → Bool)) (cb : List Bool → Bool),
      (toMDTAux qs cb).height = qs.length from h t.queries t.combine
  intro qs
  induction qs with
  | nil => intro _; rfl
  | cons q rest ih =>
      intro cb
      simp only [toMDTAux, MDT.height, List.length_cons, ih]
      omega

/-- Exact evaluation agreement `t.toMDT.eval x = t.eval x`. -/
theorem toMDT_eval {n : Nat} (t : NonAdaptiveMDT n) (x : Assignment n) :
    t.toMDT.eval x = t.eval x := by
  dsimp only [toMDT, eval]
  suffices h : ∀ (qs : List (Assignment n → Bool)) (cb : List Bool → Bool),
      (toMDTAux qs cb).eval x = cb (qs.map fun q => q x) from h t.queries t.combine
  intro qs
  induction qs with
  | nil => intro _; rfl
  | cons q rest ih =>
      intro cb
      simp only [toMDTAux, MDT.eval, List.map_cons]
      cases hq : q x
      · simp [ih]
      · simp [ih]

/-- Monotonicity of queries passes from `t.queries` to `t.toMDT`. -/
theorem toMDT_allQueries {n : Nat} (t : NonAdaptiveMDT n) (P : (Assignment n → Bool) → Prop)
    (hP : ∀ q ∈ t.queries, P q) : t.toMDT.AllQueries P := by
  dsimp only [toMDT]
  suffices h : ∀ (qs : List (Assignment n → Bool)) (cb : List Bool → Bool),
      (∀ q ∈ qs, P q) → (toMDTAux qs cb).AllQueries P from h t.queries t.combine hP
  intro qs
  induction qs with
  | nil => intro _ _; trivial
  | cons q rest ih =>
      intro cb hq
      exact ⟨hq q List.mem_cons_self,
        ih _ (fun q' hq' => hq q' (List.mem_cons_of_mem q hq')),
        ih _ (fun q' hq' => hq q' (List.mem_cons_of_mem q hq'))⟩

end NonAdaptiveMDT

/-- Monotone decision list (`MDL`): ordered pairs `(query, constant)` returning the first active
constant. -/
abbrev MDL (n : Nat) : Type := List ((Assignment n → Bool) × Bool)

namespace MDL

/-- Evaluates an `MDL` on input `x` by returning the answer of the first satisfied query. -/
def eval {n : Nat} : MDL n → Assignment n → Bool
  | [], _ => false
  | (q, c) :: rest, x => if q x then c else eval rest x

/-- Predicate expressing that every query in `L` satisfies `P`. -/
def AllQueries {n : Nat} (P : (Assignment n → Bool) → Prop) (L : MDL n) : Prop :=
  ∀ p ∈ L, P p.1

/-- Predicate expressing that every input activates at least one entry in `L`. -/
def IsTotal {n : Nat} (L : MDL n) : Prop :=
  ∀ x : Assignment n, ∃ p ∈ L, p.1 x = true

/-- Valid monotone decision list: monotone queries and total activation. -/
def IsValid {n : Nat} (L : MDL n) : Prop :=
  L.AllQueries IsMonotoneFn ∧ L.IsTotal

end MDL

/-- Edge label in a Model-1 non-deterministic monotone decision tree: a function `q` optionally
negated. -/
structure NMDT1Label (n : Nat) : Type where
  -- Underlying query function (monotone in valid trees).
  q : Assignment n → Bool
  -- Whether the edge tests `!q x` instead of `q x`.
  negated : Bool

namespace NMDT1Label

/-- Evaluates whether an edge labeled `lbl` is active on input `x`. -/
def eval {n : Nat} (lbl : NMDT1Label n) (x : Assignment n) : Bool :=
  if lbl.negated then !(lbl.q x) else lbl.q x

end NMDT1Label

/-- Model-1 non-deterministic monotone decision tree (`AJS23 §6.1`): edges carry monotone or
negated-monotone labels. -/
inductive NMDT1 (n : Nat) : Type where
  | leaf (val : Bool) : NMDT1 n
  | node (edges : List (NMDT1Label n × NMDT1 n)) : NMDT1 n

namespace NMDT1

mutual
  /-- Acceptance of input `x` in `NMDT1`: existence of an active path to a `1`-labeled leaf. -/
  def eval {n : Nat} : NMDT1 n → Assignment n → Bool
    | .leaf val, _ => val
    | .node edges, x => evalEdges edges x

  /-- Auxiliary disjunction over outgoing labeled edges of a Model-1 node. -/
  def evalEdges {n : Nat} : List (NMDT1Label n × NMDT1 n) → Assignment n → Bool
    | [], _ => false
    | e :: es, x => (e.1.eval x && eval e.2 x) || evalEdges es x
end

mutual
  /-- Height (maximum number of internal nodes along any root-to-leaf path). -/
  def height {n : Nat} : NMDT1 n → Nat
    | .leaf _ => 0
    | .node edges => heightEdges edges

  /-- Maximum height `1 + child.height` over outgoing Model-1 edges. -/
  def heightEdges {n : Nat} : List (NMDT1Label n × NMDT1 n) → Nat
    | [] => 0
    | e :: es => max (height e.2 + 1) (heightEdges es)
end

mutual
  /-- Number of `1`-labeled leaves in a Model-1 tree. -/
  def oneLeafCount {n : Nat} : NMDT1 n → Nat
    | .leaf true => 1
    | .leaf false => 0
    | .node edges => oneLeafEdges edges

  /-- Total `1`-leaf count across a list of Model-1 outgoing edges. -/
  def oneLeafEdges {n : Nat} : List (NMDT1Label n × NMDT1 n) → Nat
    | [] => 0
    | e :: es => oneLeafCount e.2 + oneLeafEdges es
end

mutual
  /-- Validity of `NMDT1`: every edge query `lbl.q` is monotone. -/
  def IsValid {n : Nat} : NMDT1 n → Prop
    | .leaf _ => True
    | .node edges => IsValidEdges edges

  /-- Edge-list validity helper for `NMDT1`. -/
  def IsValidEdges {n : Nat} : List (NMDT1Label n × NMDT1 n) → Prop
    | [] => True
    | e :: es => IsMonotoneFn e.1.q ∧ IsValid e.2 ∧ IsValidEdges es
end

end NMDT1

/-- Model-2 non-deterministic monotone decision tree (`AJS23 §6.1`): internal nodes carry monotone
queries and edges carry Boolean labels. -/
inductive NMDT2 (n : Nat) : Type where
  | leaf (val : Bool) : NMDT2 n
  | node (q : Assignment n → Bool) (edges : List (Bool × NMDT2 n)) : NMDT2 n

namespace NMDT2

mutual
  /-- Acceptance of input `x` in `NMDT2`. -/
  def eval {n : Nat} : NMDT2 n → Assignment n → Bool
    | .leaf val, _ => val
    | .node q edges, x => evalEdges q edges x

  /-- Auxiliary edge disjunction for a Model-2 node labeled by `q`. -/
  def evalEdges {n : Nat} (q : Assignment n → Bool) : List (Bool × NMDT2 n) → Assignment n → Bool
    | [], _ => false
    | e :: es, x => ((q x == e.1) && eval e.2 x) || evalEdges q es x
end

mutual
  /-- Height (maximum number of internal nodes along any root-to-leaf path). -/
  def height {n : Nat} : NMDT2 n → Nat
    | .leaf _ => 0
    | .node _ edges => heightEdges edges

  /-- Maximum height `1 + child.height` over outgoing Model-2 edges. -/
  def heightEdges {n : Nat} : List (Bool × NMDT2 n) → Nat
    | [] => 0
    | e :: es => max (height e.2 + 1) (heightEdges es)
end

mutual
  /-- Validity of `NMDT2`: every internal node function `q` is monotone. -/
  def IsValid {n : Nat} : NMDT2 n → Prop
    | .leaf _ => True
    | .node q edges => IsMonotoneFn q ∧ IsValidEdges edges

  /-- Edge-list validity helper for `NMDT2`. -/
  def IsValidEdges {n : Nat} : List (Bool × NMDT2 n) → Prop
    | [] => True
    | e :: es => IsValid e.2 ∧ IsValidEdges es
end

end NMDT2

mutual
  /-- Converts a Model-2 NMDT into an equivalent Model-1 NMDT of the same height. -/
  def nmdt2_to_nmdt1 {n : Nat} : NMDT2 n → NMDT1 n
    | .leaf val => .leaf val
    | .node q edges => .node (nmdt2_to_nmdt1Edges q edges)

  /-- Edge-list conversion helper for `nmdt2_to_nmdt1`. -/
  def nmdt2_to_nmdt1Edges {n : Nat} (q : Assignment n → Bool) :
      List (Bool × NMDT2 n) → List (NMDT1Label n × NMDT1 n)
    | [] => []
    | e :: es => (⟨q, !e.1⟩, nmdt2_to_nmdt1 e.2) :: nmdt2_to_nmdt1Edges q es
end

mutual
  /-- Structural validity/evaluation/height proof for `nmdt2_to_nmdt1`. -/
  theorem nmdt2_to_nmdt1_spec {n : Nat} :
      ∀ t : NMDT2 n,
        (t.IsValid → (nmdt2_to_nmdt1 t).IsValid) ∧
        (∀ x, (nmdt2_to_nmdt1 t).eval x = t.eval x) ∧
        (nmdt2_to_nmdt1 t).height ≤ t.height
    | .leaf _ => ⟨fun _ => trivial, fun _ => rfl, le_refl 0⟩
    | .node q edges => nmdt2_to_nmdt1Edges_spec q edges

  /-- Structural specification for `nmdt2_to_nmdt1Edges`. -/
  theorem nmdt2_to_nmdt1Edges_spec {n : Nat} (q : Assignment n → Bool) :
      ∀ es : List (Bool × NMDT2 n),
        ((IsMonotoneFn q ∧ NMDT2.IsValidEdges es) →
          NMDT1.IsValidEdges (nmdt2_to_nmdt1Edges q es)) ∧
        (∀ x, NMDT1.evalEdges (nmdt2_to_nmdt1Edges q es) x = NMDT2.evalEdges q es x) ∧
        NMDT1.heightEdges (nmdt2_to_nmdt1Edges q es) ≤ NMDT2.heightEdges es
    | [] => ⟨fun _ => trivial, fun _ => rfl, le_refl 0⟩
    | e :: es => by
        have hhead := nmdt2_to_nmdt1_spec e.2
        have htail := nmdt2_to_nmdt1Edges_spec q es
        refine ⟨fun ⟨hq, he, hes⟩ => ⟨hq, hhead.1 he, htail.1 ⟨hq, hes⟩⟩, fun x => ?_, ?_⟩
        · simp only [nmdt2_to_nmdt1Edges, NMDT1.evalEdges, NMDT2.evalEdges, hhead.2.1 x,
            htail.2.1 x, NMDT1Label.eval]
          cases q x <;> cases e.1 <;> simp
        · simp only [nmdt2_to_nmdt1Edges, NMDT1.heightEdges, NMDT2.heightEdges]
          exact max_le_max (Nat.add_le_add_right hhead.2.2 1) htail.2.2
end

mutual
  /-- **`Lemma 6.1` Conversion:** transforms a Model-1 NMDT into a Model-2 NMDT of height at most
  `2 * T.height` computing the exact same Boolean function. -/
  def nmdt1_to_nmdt2 {n : Nat} : NMDT1 n → NMDT2 n
    | .leaf val => .leaf val
    | .node edges => .node (fun _ => true) (nmdt1_to_nmdt2Edges edges)

  /-- Edge-list conversion helper for `ajs23_lemma6_1`. -/
  def nmdt1_to_nmdt2Edges {n : Nat} :
      List (NMDT1Label n × NMDT1 n) → List (Bool × NMDT2 n)
    | [] => []
    | e :: es => (true, .node e.1.q [(!e.1.negated, nmdt1_to_nmdt2 e.2)]) :: nmdt1_to_nmdt2Edges es
end

mutual
  /-- **`Lemma 6.1` (Model-1 to Model-2 Simulation):** `nmdt1_to_nmdt2 t` preserves validity,
  exact evaluation, and increases height by at most a factor of `2`. -/
  theorem ajs23_lemma6_1 {n : Nat} :
      ∀ t : NMDT1 n,
        (t.IsValid → (nmdt1_to_nmdt2 t).IsValid) ∧
        (∀ x, (nmdt1_to_nmdt2 t).eval x = t.eval x) ∧
        (nmdt1_to_nmdt2 t).height ≤ 2 * t.height
    | .leaf _ => ⟨fun _ => trivial, fun _ => rfl, le_refl 0⟩
    | .node edges => by
        have h := ajs23_lemma6_1Edges edges
        exact ⟨fun hv => ⟨isMonotoneFn_const true, h.1 hv⟩, h.2.1, h.2.2⟩

  /-- Edge-list specification for `ajs23_lemma6_1`. -/
  theorem ajs23_lemma6_1Edges {n : Nat} :
      ∀ es : List (NMDT1Label n × NMDT1 n),
        (NMDT1.IsValidEdges es → NMDT2.IsValidEdges (nmdt1_to_nmdt2Edges es)) ∧
        (∀ x, NMDT2.evalEdges (fun _ => true) (nmdt1_to_nmdt2Edges es) x = NMDT1.evalEdges es x) ∧
        NMDT2.heightEdges (nmdt1_to_nmdt2Edges es) ≤ 2 * NMDT1.heightEdges es
    | [] => ⟨fun _ => trivial, fun _ => rfl, le_refl 0⟩
    | e :: es => by
        have hhead := ajs23_lemma6_1 e.2
        have htail := ajs23_lemma6_1Edges es
        refine ⟨fun ⟨hq, he, hes⟩ => ⟨⟨hq, hhead.1 he, trivial⟩, htail.1 hes⟩, fun x => ?_, ?_⟩
        · dsimp only [nmdt1_to_nmdt2Edges, NMDT2.evalEdges, NMDT1.evalEdges]
          rw [htail.2.1 x]
          congr 1
          simp only [NMDT2.eval, NMDT2.evalEdges, hhead.2.1 x, NMDT1Label.eval]
          cases e.1.negated <;> cases e.1.q x <;> simp
        · simp only [nmdt1_to_nmdt2Edges, NMDT2.heightEdges, NMDT1.heightEdges, NMDT2.height]
          have h1 : (max ((nmdt1_to_nmdt2 e.2).height + 1) 0 + 1) ≤ 2 * (e.2.height + 1) := by
            have := hhead.2.2
            omega
          have := htail.2.2
          omega
end

/-- Randomized monotone decision tree (`RMDT`) with unbiased coin-flip nodes (`rand`) and
monotone query nodes (`branch`). -/
inductive RMDT (n : Nat) : Type where
  | leaf (val : Bool) : RMDT n
  | rand (lo hi : RMDT n) : RMDT n
  | branch (q : Assignment n → Bool) (lo hi : RMDT n) : RMDT n

namespace RMDT

/-- Exact acceptance probability `Pr[T(x) = 1] : Rat` over internal coin flips. -/
def probOne {n : Nat} : RMDT n → Assignment n → Rat
  | .leaf true, _ => 1
  | .leaf false, _ => 0
  | .rand lo hi, x => (lo.probOne x + hi.probOne x) / 2
  | .branch q lo hi, x => if q x then hi.probOne x else lo.probOne x

/-- Exact `probOne` range invariant `0 ≤ probOne ≤ 1`. -/
theorem probOne_bounds {n : Nat} :
    ∀ (t : RMDT n) (x : Assignment n), 0 ≤ t.probOne x ∧ t.probOne x ≤ 1
  | .leaf true, _ => by dsimp only [probOne]; exact ⟨by norm_num, by norm_num⟩
  | .leaf false, _ => by dsimp only [probOne]; exact ⟨by norm_num, by norm_num⟩
  | .rand lo hi, x => by
      have h1 := probOne_bounds lo x
      have h2 := probOne_bounds hi x
      dsimp only [probOne]
      constructor <;> linarith
  | .branch q lo hi, x => by
      have h1 := probOne_bounds lo x
      have h2 := probOne_bounds hi x
      dsimp only [probOne]
      cases q x <;> simp [h1, h2]

/-- Total tree height (maximum number of internal `rand` + `branch` nodes along any path). -/
def height {n : Nat} : RMDT n → Nat
  | .leaf _ => 0
  | .rand lo hi => 1 + max lo.height hi.height
  | .branch _ lo hi => 1 + max lo.height hi.height

/-- Query depth (maximum number of `branch` nodes along any path). -/
def queryDepth {n : Nat} : RMDT n → Nat
  | .leaf _ => 0
  | .rand lo hi => max lo.queryDepth hi.queryDepth
  | .branch _ lo hi => 1 + max lo.queryDepth hi.queryDepth

/-- Total number of leaves in an `RMDT`. -/
def leafCount {n : Nat} : RMDT n → Nat
  | .leaf _ => 1
  | .rand lo hi => lo.leafCount + hi.leafCount
  | .branch _ lo hi => lo.leafCount + hi.leafCount

/-- Number of `1`-labeled leaves in an `RMDT`. -/
def oneLeafCount {n : Nat} : RMDT n → Nat
  | .leaf true => 1
  | .leaf false => 0
  | .rand lo hi => lo.oneLeafCount + hi.oneLeafCount
  | .branch _ lo hi => lo.oneLeafCount + hi.oneLeafCount

/-- Number of `0`-labeled leaves in an `RMDT`. -/
def zeroLeafCount {n : Nat} : RMDT n → Nat
  | .leaf true => 0
  | .leaf false => 1
  | .rand lo hi => lo.zeroLeafCount + hi.zeroLeafCount
  | .branch _ lo hi => lo.zeroLeafCount + hi.zeroLeafCount

/-- Leaf count identity `oneLeafCount + zeroLeafCount = leafCount`. -/
theorem one_add_zero_leafCount {n : Nat} :
    ∀ t : RMDT n, t.oneLeafCount + t.zeroLeafCount = t.leafCount
  | .leaf true => rfl
  | .leaf false => rfl
  | .rand lo hi => by
      have h1 := one_add_zero_leafCount lo
      have h2 := one_add_zero_leafCount hi
      simp only [oneLeafCount, zeroLeafCount, leafCount]; omega
  | .branch _ lo hi => by
      have h1 := one_add_zero_leafCount lo
      have h2 := one_add_zero_leafCount hi
      simp only [oneLeafCount, zeroLeafCount, leafCount]; omega

/-- Upper bound `leafCount ≤ 2 ^ height`. -/
theorem leafCount_le_pow_height {n : Nat} : ∀ t : RMDT n, t.leafCount ≤ 2 ^ t.height
  | .leaf _ => by simp [leafCount, height]
  | .rand lo hi => by
      have h1 := leafCount_le_pow_height lo
      have h2 := leafCount_le_pow_height hi
      have hp1 : 2 ^ lo.height ≤ 2 ^ max lo.height hi.height :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hp2 : 2 ^ hi.height ≤ 2 ^ max lo.height hi.height :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      simp only [leafCount, height, Nat.pow_add, Nat.pow_one]; omega
  | .branch _ lo hi => by
      have h1 := leafCount_le_pow_height lo
      have h2 := leafCount_le_pow_height hi
      have hp1 : 2 ^ lo.height ≤ 2 ^ max lo.height hi.height :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hp2 : 2 ^ hi.height ≤ 2 ^ max lo.height hi.height :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      simp only [leafCount, height, Nat.pow_add, Nat.pow_one]; omega

/-- Label of the right-most leaf reached by taking every `hi` (`1`) branch. -/
def rightmostLeaf {n : Nat} : RMDT n → Bool
  | .leaf b => b
  | .rand _ hi => hi.rightmostLeaf
  | .branch _ _ hi => hi.rightmostLeaf

/-- Negates every leaf label of an `RMDT`. -/
def flipLeaves {n : Nat} : RMDT n → RMDT n
  | .leaf b => .leaf (!b)
  | .rand lo hi => .rand lo.flipLeaves hi.flipLeaves
  | .branch q lo hi => .branch q lo.flipLeaves hi.flipLeaves

/-- Every internal `branch` query satisfies `P`. -/
def AllQueries {n : Nat} (P : (Assignment n → Bool) → Prop) : RMDT n → Prop
  | .leaf _ => True
  | .rand lo hi => lo.AllQueries P ∧ hi.AllQueries P
  | .branch q lo hi => P q ∧ lo.AllQueries P ∧ hi.AllQueries P

/-- Validity of `RMDT`: every query node carries a monotone function. -/
def IsMonotone {n : Nat} (t : RMDT n) : Prop :=
  t.AllQueries IsMonotoneFn

/-- Bounded-error `2/3`-computation predicate for an `RMDT`. -/
def Computes {n : Nat} (t : RMDT n) (f : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, if f x then (2 / 3 : Rat) ≤ t.probOne x else t.probOne x ≤ (1 / 3 : Rat)

/-- Properties of `flipLeaves`: preserves height/monotonicity, complements `probOne` and
`rightmostLeaf`, and swaps leaf counts. -/
theorem flipLeaves_spec {n : Nat} (t : RMDT n) :
    t.flipLeaves.height = t.height ∧
    t.flipLeaves.queryDepth = t.queryDepth ∧
    t.flipLeaves.oneLeafCount = t.zeroLeafCount ∧
    t.flipLeaves.zeroLeafCount = t.oneLeafCount ∧
    t.flipLeaves.rightmostLeaf = !(t.rightmostLeaf) ∧
    (∀ P, t.AllQueries P → t.flipLeaves.AllQueries P) ∧
    (∀ x, t.flipLeaves.probOne x = 1 - t.probOne x) := by
  induction t with
  | leaf b =>
      cases b <;>
        simp [flipLeaves, height, queryDepth, oneLeafCount, zeroLeafCount, rightmostLeaf,
          AllQueries, probOne]
  | rand lo hi ilo ihi =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [flipLeaves, height, ilo.1, ihi.1]
      · simp [flipLeaves, queryDepth, ilo.2.1, ihi.2.1]
      · simp [flipLeaves, oneLeafCount, zeroLeafCount, ilo.2.2.1, ihi.2.2.1]
      · simp [flipLeaves, zeroLeafCount, oneLeafCount, ilo.2.2.2.1, ihi.2.2.2.1]
      · simp [flipLeaves, rightmostLeaf, ihi.2.2.2.2.1]
      · exact fun P ⟨hl, hr⟩ => ⟨ilo.2.2.2.2.2.1 P hl, ihi.2.2.2.2.2.1 P hr⟩
      · intro x
        simp only [flipLeaves, probOne, ilo.2.2.2.2.2.2 x, ihi.2.2.2.2.2.2 x]
        ring
  | branch q lo hi ilo ihi =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [flipLeaves, height, ilo.1, ihi.1]
      · simp [flipLeaves, queryDepth, ilo.2.1, ihi.2.1]
      · simp [flipLeaves, oneLeafCount, zeroLeafCount, ilo.2.2.1, ihi.2.2.1]
      · simp [flipLeaves, zeroLeafCount, oneLeafCount, ilo.2.2.2.1, ihi.2.2.2.1]
      · simp [flipLeaves, rightmostLeaf, ihi.2.2.2.2.1]
      · exact fun P ⟨hq, hl, hr⟩ => ⟨hq, ilo.2.2.2.2.2.1 P hl, ihi.2.2.2.2.2.1 P hr⟩
      · intro x
        simp only [flipLeaves, probOne, ilo.2.2.2.2.2.2 x, ihi.2.2.2.2.2.2 x]
        cases q x <;> simp

end RMDT

/-- Embeds a deterministic `MDT n` as a zero-randomness `RMDT n`. -/
def mdt_to_RMDT {n : Nat} : MDT n → RMDT n
  | .leaf v => .leaf v
  | .branch q lo hi => .branch q (mdt_to_RMDT lo) (mdt_to_RMDT hi)

/-- `mdt_to_RMDT` preserves height, queries, and exact acceptance probability (`0` or `1`). -/
theorem mdt_to_RMDT_spec {n : Nat} :
    ∀ t : MDT n,
      (mdt_to_RMDT t).height = t.height ∧
      (∀ P, t.AllQueries P → (mdt_to_RMDT t).AllQueries P) ∧
      (∀ x, (mdt_to_RMDT t).probOne x = if t.eval x then 1 else 0)
  | .leaf v => ⟨rfl, fun _ _ => trivial, fun _ => by cases v <;> rfl⟩
  | .branch q lo hi => by
      have hlo := mdt_to_RMDT_spec lo
      have hhi := mdt_to_RMDT_spec hi
      refine ⟨by simp [mdt_to_RMDT, RMDT.height, MDT.height, hlo.1, hhi.1],
        fun P ⟨hq, hl, hr⟩ => ⟨hq, hlo.2.1 P hl, hhi.2.1 P hr⟩, fun x => ?_⟩
      simp only [mdt_to_RMDT, RMDT.probOne, MDT.eval, hlo.2.2 x, hhi.2.2 x]
      by_cases hqx : q x = true <;> simp [hqx]

-- Equal-weight `1/2` convex mixture of two finite distributions.
private noncomputable def finDistHalfMix {α : Type} (D₁ D₂ : FinDist α) : FinDist α where
  entries := (D₁.entries.map fun e => (e.1 / 2, e.2)) ++ (D₂.entries.map fun e => (e.1 / 2, e.2))
  nonneg := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp h
      exact div_nonneg (D₁.nonneg e₀ he₀) (by norm_num)
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp h
      exact div_nonneg (D₂.nonneg e₀ he₀) (by norm_num)
  sum_one := by
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have hsum : ∀ (l : List (ℝ × α)),
        (l.map (Prod.fst ∘ fun e : ℝ × α => (e.1 / 2, e.2))).sum =
        (l.map Prod.fst).sum / 2 := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih => simp [ih]; ring
    rw [hsum D₁.entries, hsum D₂.entries, D₁.sum_one, D₂.sum_one]
    norm_num

-- Combines two `FinDist (MDT n)` along a shared root query `q`.
private noncomputable def finDistBranch {n : Nat} (q : Assignment n → Bool)
    (D₁ D₂ : FinDist (MDT n)) : FinDist (MDT n) where
  entries := D₁.entries.flatMap fun e₁ =>
    D₂.entries.map fun e₂ => (e₁.1 * e₂.1, .branch q e₁.2 e₂.2)
  nonneg := by
    intro e he
    obtain ⟨e₁, he₁, hmap⟩ := List.mem_flatMap.mp he
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hmap
    exact mul_nonneg (D₁.nonneg e₁ he₁) (D₂.nonneg e₂ he₂)
  sum_one := by
    have haux : ∀ (L₁ : List (ℝ × MDT n)),
        ((L₁.flatMap fun e₁ =>
            D₂.entries.map fun e₂ => (e₁.1 * e₂.1, MDT.branch q e₁.2 e₂.2)).map
          Prod.fst).sum = (L₁.map Prod.fst).sum * (D₂.entries.map Prod.fst).sum := by
      intro L₁
      induction L₁ with
      | nil => simp
      | cons a rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, ih]
          have hsub : ((D₂.entries.map fun e₂ =>
              (a.1 * e₂.1, MDT.branch q a.2 e₂.2)).map Prod.fst).sum =
              a.1 * (D₂.entries.map Prod.fst).sum := by
            clear ih
            induction D₂.entries with
            | nil => simp
            | cons b bs ihb => simp only [List.map_cons, List.sum_cons, ihb]; ring
          rw [hsub]
          ring
    rw [haux D₁.entries, D₁.sum_one, D₂.sum_one, mul_one]

/-- Converts any `RMDT n` to a finite probability distribution over deterministic `MDT n`s. -/
noncomputable def rmdt_to_FinDist {n : Nat} : RMDT n → FinDist (MDT n)
  | .leaf v => FinDist.pure (.leaf v)
  | .rand lo hi => finDistHalfMix (rmdt_to_FinDist lo) (rmdt_to_FinDist hi)
  | .branch q lo hi => finDistBranch q (rmdt_to_FinDist lo) (rmdt_to_FinDist hi)

/-- `rmdt_to_FinDist` matches acceptance probabilities `(t.probOne x : ℝ)` and preserves query
bounds and query depth. -/
theorem rmdt_to_FinDist_spec {n : Nat} :
    ∀ t : RMDT n,
      (∀ x, (rmdt_to_FinDist t).prob (fun d => d.eval x) = ((t.probOne x : Rat) : ℝ)) ∧
      (∀ e ∈ (rmdt_to_FinDist t).entries, e.2.height ≤ t.queryDepth) ∧
      (∀ P, t.AllQueries P → ∀ e ∈ (rmdt_to_FinDist t).entries, e.2.AllQueries P)
  | .leaf v => by
      refine ⟨fun x => ?_, fun e he => ?_, fun P _ e he => ?_⟩
      · cases v <;> simp [rmdt_to_FinDist, FinDist.prob, FinDist.expect, FinDist.pure,
          MDT.eval, RMDT.probOne]
      · simp only [rmdt_to_FinDist, FinDist.pure, List.mem_singleton] at he
        subst he; exact le_refl 0
      · simp only [rmdt_to_FinDist, FinDist.pure, List.mem_singleton] at he
        subst he; trivial
  | .rand lo hi => by
      have ilo := rmdt_to_FinDist_spec lo
      have ihi := rmdt_to_FinDist_spec hi
      refine ⟨fun x => ?_, fun e he => ?_, fun P ⟨hl, hr⟩ e he => ?_⟩
      · have hmix : ∀ (D₁ D₂ : FinDist (MDT n)) (g : MDT n → ℝ),
            (finDistHalfMix D₁ D₂).expect g = (D₁.expect g + D₂.expect g) / 2 := by
          intro D₁ D₂ g
          simp only [finDistHalfMix, FinDist.expect, List.map_append, List.sum_append,
            List.map_map]
          have hsum : ∀ (l : List (ℝ × MDT n)),
              (l.map (fun e => e.1 / 2 * g e.2)).sum = (l.map (fun e => e.1 * g e.2)).sum / 2 := by
            intro l
            induction l with
            | nil => simp
            | cons a as ih => simp [ih]; ring
          have h1 : (D₁.entries.map ((fun e : ℝ × MDT n => e.1 * g e.2) ∘
              fun e => (e.1 / 2, e.2))).sum = (D₁.entries.map fun e => e.1 * g e.2).sum / 2 := by
            simpa [Function.comp_def] using hsum D₁.entries
          have h2 : (D₂.entries.map ((fun e : ℝ × MDT n => e.1 * g e.2) ∘
              fun e => (e.1 / 2, e.2))).sum = (D₂.entries.map fun e => e.1 * g e.2).sum / 2 := by
            simpa [Function.comp_def] using hsum D₂.entries
          rw [h1, h2]
          ring
        dsimp only [rmdt_to_FinDist]
        rw [FinDist.prob, hmix, ← FinDist.prob, ← FinDist.prob, ilo.1 x, ihi.1 x]
        simp only [RMDT.probOne, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      · simp only [rmdt_to_FinDist, finDistHalfMix, List.mem_append, List.mem_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
        · exact le_trans (ilo.2.1 e₀ he₀) (Nat.le_max_left _ _)
        · exact le_trans (ihi.2.1 e₀ he₀) (Nat.le_max_right _ _)
      · simp only [rmdt_to_FinDist, finDistHalfMix, List.mem_append, List.mem_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
        · exact ilo.2.2 P hl e₀ he₀
        · exact ihi.2.2 P hr e₀ he₀
  | .branch q lo hi => by
      have ilo := rmdt_to_FinDist_spec lo
      have ihi := rmdt_to_FinDist_spec hi
      refine ⟨fun x => ?_, fun e he => ?_, fun P ⟨hq, hl, hr⟩ e he => ?_⟩
      · have hprod : ∀ (D₁ D₂ : FinDist (MDT n)),
            (finDistBranch q D₁ D₂).prob (fun d => d.eval x) =
            if q x then D₂.prob (fun d => d.eval x) else D₁.prob (fun d => d.eval x) := by
          intro D₁ D₂
          simp only [finDistBranch, FinDist.prob, FinDist.expect]
          have haux : ∀ (L₁ : List (ℝ × MDT n)),
              ((L₁.flatMap fun e₁ => D₂.entries.map fun e₂ => (e₁.1 * e₂.1, MDT.branch q e₁.2 e₂.2)).map
                fun e => e.1 * (if e.2.eval x then (1 : ℝ) else 0)).sum =
              if q x then (L₁.map Prod.fst).sum *
                (D₂.entries.map fun e₂ => e₂.1 * (if e₂.2.eval x then (1 : ℝ) else 0)).sum
              else (L₁.map fun e₁ => e₁.1 * (if e₁.2.eval x then (1 : ℝ) else 0)).sum *
                (D₂.entries.map Prod.fst).sum := by
            intro L₁
            induction L₁ with
            | nil => cases q x <;> simp
            | cons a as ih =>
                simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
                  List.map_cons, List.sum_cons]
                have hinner :
                    ((D₂.entries.map fun e₂ =>
                      (a.1 * e₂.1, MDT.branch q a.2 e₂.2)).map fun e =>
                      e.1 * (if e.2.eval x then (1 : ℝ) else 0)).sum =
                    if q x then a.1 *
                      (D₂.entries.map fun e₂ => e₂.1 * (if e₂.2.eval x then (1 : ℝ) else 0)).sum
                    else (a.1 * (if a.2.eval x then (1 : ℝ) else 0)) * (D₂.entries.map Prod.fst).sum := by
                  clear ih
                  induction D₂.entries with
                  | nil => cases q x <;> simp
                  | cons b bs ihb =>
                      simp only [List.map_cons, List.sum_cons, MDT.eval] at ihb ⊢
                      by_cases hqx : q x = true
                      · simp only [hqx, ↓reduceIte] at ihb ⊢
                        rw [ihb]; ring
                      · have hqf : q x = false := Bool.eq_false_iff.mpr hqx
                        simp only [hqf, Bool.false_eq_true, ↓reduceIte] at ihb ⊢
                        rw [ihb]; ring
                rw [hinner]
                by_cases hqx : q x = true
                · simp only [hqx, ↓reduceIte]; ring
                · have hqf : q x = false := Bool.eq_false_iff.mpr hqx
                  simp only [hqf, Bool.false_eq_true, ↓reduceIte]; ring
          rw [haux D₁.entries, D₁.sum_one, D₂.sum_one]
          cases q x <;> simp
        simp only [rmdt_to_FinDist, hprod, ilo.1 x, ihi.1 x, RMDT.probOne]
        cases q x <;> simp
      · simp only [rmdt_to_FinDist, finDistBranch, List.mem_flatMap, List.mem_map] at he
        rcases he with ⟨e₁, he₁, e₂, he₂, rfl⟩
        have h1 := ilo.2.1 e₁ he₁
        have h2 := ihi.2.1 e₂ he₂
        simp only [MDT.height, RMDT.queryDepth]
        have := max_le_max h1 h2
        omega
      · simp only [rmdt_to_FinDist, finDistBranch, List.mem_flatMap, List.mem_map] at he
        rcases he with ⟨e₁, he₁, e₂, he₂, rfl⟩
        exact ⟨hq, ilo.2.2 P hl e₁ he₁, ihi.2.2 P hr e₂ he₂⟩

/-- Bridges `RandomizedQueryAndCommCore.RandDT n Bool` directly into `FinDist (MDT n)` with exact
probability and depth preservation. -/
noncomputable def randDT_to_FinDistMDT {n : Nat} (T : RandDT n Bool) : FinDist (MDT n) :=
  T.map queryDT_to_MDT

/-- `randDT_to_FinDistMDT` preserves acceptance probabilities, monotonicity, and query depth. -/
theorem randDT_to_FinDistMDT_spec {n : Nat} (T : RandDT n Bool) :
    (∀ x, (randDT_to_FinDistMDT T).prob (fun d => d.eval x) =
      T.prob (fun t => t.eval x)) ∧
    (∀ e ∈ (randDT_to_FinDistMDT T).entries,
      e.2.IsMonotone ∧ e.2.height ≤ T.depth) := by
  refine ⟨fun x => ?_, fun e he => ?_⟩
  · simp only [randDT_to_FinDistMDT, FinDist.prob, FinDist.expect, FinDist.map, List.map_map]
    congr 1
    refine List.map_congr_left ?_
    intro a _
    simp [queryDT_to_MDT_eval]
  · simp only [randDT_to_FinDistMDT, FinDist.map, List.mem_map] at he
    rcases he with ⟨a, ha, rfl⟩
    exact ⟨queryDT_to_MDT_isMonotone a.2,
      le_trans (queryDT_to_MDT_height a.2) (T.dtDepth_le_depth a ha)⟩

/-- Query-set Randomized Monotone Decision Tree (`WRMDT`, `AJS23 §7.1` / `Thm 7.2`): each internal
node draws uniformly at random from a nonempty list of `w` monotone queries. -/
inductive WRMDT (n : Nat) : Type where
  | leaf (val : Bool) : WRMDT n
  | node (queries : List (Assignment n → Bool)) (lo hi : WRMDT n) : WRMDT n

namespace WRMDT

/-- Height (maximum number of internal query-set nodes along any root-to-leaf path). -/
def height {n : Nat} : WRMDT n → Nat
  | .leaf _ => 0
  | .node _ lo hi => 1 + max lo.height hi.height

/-- Uniform query-set cardinality constraint (`queries.length = w`, with `0 < w`). -/
def UniformWidth (w : Nat) {n : Nat} : WRMDT n → Prop
  | .leaf _ => True
  | .node qs lo hi => qs.length = w ∧ UniformWidth w lo ∧ UniformWidth w hi

/-- Validity: every query in every internal query set is monotone. -/
def IsMonotone {n : Nat} : WRMDT n → Prop
  | .leaf _ => True
  | .node qs lo hi => (∀ q ∈ qs, IsMonotoneFn q) ∧ IsMonotone lo ∧ IsMonotone hi

/-- Exact acceptance probability `Pr[T(x) = 1] : Rat` under uniform query choice at each node. -/
def probOne {n : Nat} : WRMDT n → Assignment n → Rat
  | .leaf true, _ => 1
  | .leaf false, _ => 0
  | .node qs lo hi, x =>
      let ones : Rat := (qs.countP fun q => q x : Nat)
      let zeros : Rat := (qs.countP fun q => !q x : Nat)
      let denom : Rat := (qs.length : Nat)
      if qs.length = 0 then 0 else (zeros * lo.probOne x + ones * hi.probOne x) / denom

/-- Bounded-error `2/3`-computation predicate for a `WRMDT`. -/
def Computes {n : Nat} (t : WRMDT n) (f : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, if f x then (2 / 3 : Rat) ≤ t.probOne x else t.probOne x ≤ (1 / 3 : Rat)

end WRMDT

end MonotoneDecisionModels


section OffloadedDecisionTreeUtils

/-- Indexes `l₁ ++ l₂` from the right when `i - l₁.length = j`. -/
theorem getElem_append_right_of_sub {α : Type} {l₁ l₂ : List α} {i j : Nat}
    (hi : i < (l₁ ++ l₂).length) (hge : l₁.length ≤ i) (hj : j < l₂.length)
    (hij : i - l₁.length = j) : GetElem.getElem (l₁ ++ l₂) i hi = l₂[j] := by
  subst hij; exact List.getElem_append_right hge

/-- Bounds `l.foldl max init ≤ B` when `init ≤ B` and all entries satisfy `u ≤ B`. -/
theorem foldl_max_le_bound (l : List Nat) (init B : Nat) (hi : init ≤ B)
    (hl : ∀ u ∈ l, u ≤ B) : l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons a as ih =>
      exact ih _ (max_le hi (hl a List.mem_cons_self)) fun b hb => hl b (List.mem_cons_of_mem _ hb)

/-- Bounds a `foldl max` over list entries mapped via `ds.getD · 0`. -/
theorem foldl_max_getD_le_bound (l ds : List Nat) (init B : Nat) (hi : init ≤ B)
    (hl : ∀ s ∈ l, ds.getD s 0 ≤ B) :
    l.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons a as ih =>
      exact ih _ (max_le hi (hl a List.mem_cons_self)) fun b hb => hl b (List.mem_cons_of_mem _ hb)

/-- `init ≤ l.foldl max init` for any list of naturals. -/
theorem le_foldl_max_start (l : List Nat) (init : Nat) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons a as ih => exact le_trans (Nat.le_max_left init a) (ih (max init a))

/-- Every member of `l` is bounded by `l.foldl max init`. -/
theorem mem_le_foldl_max (l : List Nat) (a init : Nat) (ha : a ∈ l) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases ha
  | cons b bs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | hm
      · exact le_trans (Nat.le_max_right _ _) (le_foldl_max_start bs _)
      · exact ih _ hm

/-- If filtering by `p` preserves length, every list element satisfies `p`. -/
theorem all_eq_true_of_filter_length_eq {α : Type} (l : List α) (p : α → Bool)
    (heq : (l.filter p).length = l.length) : l.all p = true := by
  induction l with
  | nil => simp
  | cons a rs ih =>
      simp only [List.filter_cons, List.length_cons, List.all_cons] at heq ⊢
      cases hp : p a with
      | false =>
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at heq
          have := List.length_filter_le p rs
          omega
      | true =>
          simp only [hp, ↓reduceIte] at heq
          have heq' : (rs.filter p).length = rs.length := Nat.add_right_cancel heq
          simp [ih heq']

/-- Bounds `l.foldl (max · w.natAbs) init ≤ B` from per-element bounds. -/
theorem foldl_max_natAbs_le_bound (l : List Int) (init B : Nat) (hi : init ≤ B)
    (hl : ∀ w ∈ l, w.natAbs ≤ B) : l.foldl (fun m w => max m w.natAbs) init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons w ws ih =>
      exact ih _ (max_le hi (hl w List.mem_cons_self)) fun u hu => hl u (List.mem_cons_of_mem _ hu)


/-- Monotone projection decision tree reading bits `k-1 .. 0` into the prefix `List Bool` passed to `g`. -/
def prefixReadMDT {n : Nat} (g : List Bool → Bool) : ∀ (k : Nat), k ≤ n → List Bool → MDT n
  | 0, _, acc => .leaf (g acc)
  | k + 1, hk, acc =>
      .branch (fun x => x ⟨k, hk⟩)
        (prefixReadMDT g k (Nat.le_of_lt hk) (false :: acc))
        (prefixReadMDT g k (Nat.le_of_lt hk) (true :: acc))

/-- Correctness, monotonicity, and depth bound `≤ k` for `prefixReadMDT`. -/
theorem prefixReadMDT_spec {n : Nat} (g : List Bool → Bool) :
    ∀ (k : Nat) (hk : k ≤ n) (rest : List Bool),
      (prefixReadMDT g k hk rest).IsMonotone ∧
      (prefixReadMDT g k hk rest).height ≤ k ∧
      ∀ x : Assignment n,
        (prefixReadMDT g k hk rest).eval x =
          g ((List.ofFn x).take k ++ rest)
  | 0, _, rest => by
      simp [prefixReadMDT, MDT.IsMonotone, MDT.AllQueries, MDT.height, MDT.eval]
  | k + 1, hk, rest => by
      have ihf := prefixReadMDT_spec g k (Nat.le_of_lt hk) (false :: rest)
      have iht := prefixReadMDT_spec g k (Nat.le_of_lt hk) (true :: rest)
      refine ⟨⟨isMonotoneFn_proj ⟨k, hk⟩, ihf.1, iht.1⟩, ?_, fun x => ?_⟩
      · simp only [prefixReadMDT, MDT.height]; omega
      · have htake : (List.ofFn x).take (k + 1) =
            (List.ofFn x).take k ++ [x ⟨k, hk⟩] := by
          have hwof_len : (List.ofFn x).length = n := by
            simp
          have htake_len : ((List.ofFn x).take k).length = k := by
            simp [hwof_len, Nat.le_of_lt hk]
          apply List.ext_getElem
          · simp [hwof_len]; omega
          · intro i h1 _
            simp only [List.length_take, hwof_len, min_eq_left hk] at h1
            by_cases hik : i < k
            · rw [List.getElem_append_left (by rw [htake_len]; exact hik),
                List.getElem_take, List.getElem_take]
            · have hie : i = k := by omega
              subst hie
              rw [List.getElem_append_right (by rw [htake_len])]
              simp only [htake_len, Nat.sub_self, List.getElem_cons_zero]
              let tk := (List.ofFn x).take (i + 1)
              have hge : tk[i]? = some (x ⟨i, hk⟩) := by
                dsimp only [tk]
                rw [List.getElem?_take]; simp only [Nat.lt_succ_self i, ↓reduceIte]
                rw [List.getElem?_eq_getElem (by simp; exact hk)]
                simp
              have hlt_tk : i < tk.length := by
                dsimp only [tk]; simp [hwof_len]; omega
              rw [List.getElem?_eq_getElem hlt_tk] at hge
              exact Option.some.inj hge
        dsimp only [prefixReadMDT, MDT.eval]
        rw [htake, List.append_assoc, List.singleton_append]
        by_cases hxk : x ⟨k, hk⟩ = true
        · simp only [hxk, ↓reduceIte]; exact iht.2.2 x
        · have hxf : x ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hxk
          simp only [hxf, Bool.false_eq_true, ↓reduceIte]; exact ihf.2.2 x


/-- Alternating adjacent-pair witness `⋁_{j < |w|/2} (w_{2j} ∧ ¬ w_{2j+1})` (`Prop 8.2`). -/
def altPairsWord (w : List Bool) : Bool :=
  (List.range (w.length / 2)).any fun j => w.getD (2 * j) false && !w.getD (2 * j + 1) false

/-- Prefix vector of weight `k` on `2 * m` variables. -/
def altPairsPrefixVec (m k : Nat) : Assignment (2 * m) :=
  fun i => decide (i.1 < k)


/-- Reads bit `i < n` from `List.ofFn x` with default `false`. -/
theorem listOfFn_getD {n : Nat} (x : Assignment n) (i : Nat) (hi : i < n) :
    (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
  have hl : i < (List.ofFn x).length := by simp [hi]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl, Option.getD_some, List.getElem_ofFn]

/-- Evaluates `altPairsWord (List.ofFn (altPairsPrefixVec m k)) = decide (k % 2 = 1)` for `k ≤ 2 * m`. -/
theorem altPairsWord_prefixVec (m k : Nat) (hk : k ≤ 2 * m) :
    altPairsWord (List.ofFn (altPairsPrefixVec m k)) = decide (k % 2 = 1) := by
  have hwof_len : (List.ofFn (altPairsPrefixVec m k)).length = 2 * m := by
    simp
  dsimp only [altPairsWord]
  rw [hwof_len, show 2 * m / 2 = m by omega]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hbit⟩
    have hjm : j < m := List.mem_range.mp hj
    have hb1 : (List.ofFn (altPairsPrefixVec m k)).getD (2 * j) false = true :=
      (Bool.and_eq_true _ _).mp hbit |>.1
    have hb2 : (List.ofFn (altPairsPrefixVec m k)).getD (2 * j + 1) false = false := by
      simpa using (Bool.and_eq_true _ _).mp hbit |>.2
    rw [listOfFn_getD _ _ (by omega)] at hb1 hb2
    dsimp only [altPairsPrefixVec] at hb1 hb2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hb1 hb2
    omega
  · intro hodd
    refine ⟨k / 2, List.mem_range.mpr (by omega), ?_⟩
    rw [listOfFn_getD _ _ (by omega), listOfFn_getD _ _ (by omega)]
    dsimp only [altPairsPrefixVec]
    simp [show 2 * (k / 2) < k by omega, show ¬ (2 * (k / 2) + 1 < k) by omega]

/-- Alternation of `altPairsWord` on `2 * m` variables is at least `2 * m`. -/
theorem altPairs_alt_ge (m : Nat) :
    2 * m ≤ alt
      (fun x : Assignment (2 * m) => altPairsWord (List.ofFn x)) := by
  let f : Assignment (2 * m) → Bool := fun x => altPairsWord (List.ofFn x)
  let ch : Nat → List (Assignment (2 * m)) := fun k => (List.range (k + 1)).map (altPairsPrefixVec m)
  have hspec : ∀ k, k ≤ 2 * m →
      IsChain (ch k) ∧
      chainAlt f (ch k) = k := by
    intro k hk
    induction k with
    | zero => simp [ch, IsChain, chainAlt]
    | succ k ih =>
        have ih' := ih (by omega)
        have hch_rev : ∀ t, t ≤ 2 * m →
            IsChain ((List.range (t + 1)).map (altPairsPrefixVec m)) ∧
            chainAlt f ((List.range (t + 1)).map (altPairsPrefixVec m)) = t := by
          intro t; induction t with
          | zero => intro _; simp [IsChain, chainAlt]
          | succ s ihs =>
              intro hs
              have ihs' := ihs (by omega)
              have hs_lt : strictLeVec
                  (altPairsPrefixVec m s) (altPairsPrefixVec m (s + 1)) = true := by
                rw [strictLeVec_iff]
                refine ⟨fun i hi => by
                  dsimp only [altPairsPrefixVec] at hi ⊢
                  simp only [decide_eq_true_eq] at hi ⊢; omega, fun heq => ?_⟩
                have hbit := congrFun heq ⟨s, by omega⟩
                dsimp only [altPairsPrefixVec] at hbit
                simp only [show ¬ (s < s) by omega, decide_false,
                  show s < s + 1 by omega, decide_true] at hbit
                cases hbit
              have happ_ch : ∀ (a : Assignment (2 * m)) (l : List (Assignment (2 * m)))
                  (last : Assignment (2 * m)) (hne : l ≠ []),
                  IsChain l →
                  (l.getLast hne = last) →
                  strictLeVec last a = true →
                  IsChain (l ++ [a]) ∧
                    chainAlt f (l ++ [a]) =
                      chainAlt f l +
                        (if f last != f a then 1 else 0) := by
                intro a l
                induction l with
                | nil => intro _ hne; exact absurd rfl hne
                | cons u us ihu =>
                    intro last _ hl hlast hst
                    cases us with
                    | nil =>
                        simp only [List.getLast_singleton] at hlast; subst hlast
                        refine ⟨⟨hst, trivial⟩, ?_⟩
                        simp [chainAlt]
                    | cons v vs =>
                        have ihu' := ihu last (by simp) hl.2 hlast hst
                        refine ⟨⟨hl.1, ihu'.1⟩, ?_⟩
                        simp only [List.cons_append, chainAlt]
                        rw [← List.cons_append, ihu'.2]; omega
              have hne : (List.range (s + 1)).map (altPairsPrefixVec m) ≠ [] := by simp
              have hlast : ((List.range (s + 1)).map (altPairsPrefixVec m)).getLast hne =
                  altPairsPrefixVec m s := by
                rw [List.getLast_eq_getElem]
                simp
              have happ := happ_ch (altPairsPrefixVec m (s + 1))
                ((List.range (s + 1)).map (altPairsPrefixVec m))
                (altPairsPrefixVec m s) hne ihs'.1 hlast hs_lt
              have hrs : List.range (s + 1 + 1) = List.range (s + 1) ++ [s + 1] := List.range_succ
              rw [hrs, List.map_append, List.map_singleton, happ.2, ihs'.2]
              have hf1 : f (altPairsPrefixVec m s) = decide (s % 2 = 1) :=
                altPairsWord_prefixVec m s (by omega)
              have hf2 : f (altPairsPrefixVec m (s + 1)) = decide ((s + 1) % 2 = 1) :=
                altPairsWord_prefixVec m (s + 1) hs
              have hdiff : (f (altPairsPrefixVec m s) != f (altPairsPrefixVec m (s + 1))) = true := by
                rw [hf1, hf2]
                by_cases hsm : s % 2 = 0
                · simp [hsm, Nat.add_mod]
                · have hs1 : s % 2 = 1 := by omega
                  simp [hs1, Nat.add_mod]
              constructor
              · exact happ.1
              · simp [hdiff]
        exact hch_rev (k + 1) hk
  have h2m := hspec (2 * m) (le_refl _)
  calc
    2 * m = chainAlt f (ch (2 * m)) := h2m.2.symm
    _ ≤ alt (fun x : Assignment (2 * m) => altPairsWord (List.ofFn x)) :=
      chainAlt_le_alt _ (ch (2 * m)) h2m.1


/-- Abstract query decision tree parameterized by an arbitrary query representation `Q`. -/
inductive QTree (Q : Type) : Type where
  | leaf (val : Bool) : QTree Q
  | branch (q : Q) (lo hi : QTree Q) : QTree Q
  deriving DecidableEq, Repr

namespace QTree

/-- Height of a `QTree`. -/
def height {Q : Type} : QTree Q → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.height hi.height

/-- Number of leaves in a `QTree`. -/
def leafCount {Q : Type} : QTree Q → Nat
  | .leaf _ => 1
  | .branch _ lo hi => lo.leafCount + hi.leafCount

/-- Evaluates a `QTree` given query semantics `evalQ`. -/
def eval {Q : Type} {n : Nat} (evalQ : Q → (Assignment n → Bool)) : QTree Q → Assignment n → Bool
  | .leaf b, _ => b
  | .branch q lo hi, x => if evalQ q x then hi.eval evalQ x else lo.eval evalQ x

/-- Interprets a `QTree Q` as an `MDT n` via `evalQ`. -/
def toMDT {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool) : QTree Q → MDT n
  | .leaf b => .leaf b
  | .branch q lo hi => .branch (evalQ q) (lo.toMDT evalQ) (hi.toMDT evalQ)

/-- Every query appearing in a `QTree` satisfies predicate `P`. -/
def AllQueries {Q : Type} (P : Q → Prop) : QTree Q → Prop
  | .leaf _ => True
  | .branch q lo hi => P q ∧ lo.AllQueries P ∧ hi.AllQueries P

/-- Collects all accepting root-to-leaf literal paths (`[(q, branchDir)]`). -/
def acceptPathsAux {Q : Type} (acc : List (Q × Bool)) : QTree Q → List (List (Q × Bool))
  | .leaf false => []
  | .leaf true => [acc.reverse]
  | .branch q lo hi => acceptPathsAux ((q, false) :: acc) lo ++ acceptPathsAux ((q, true) :: acc) hi

/-- Accepting root-to-leaf paths of a `QTree`. -/
def acceptPaths {Q : Type} (t : QTree Q) : List (List (Q × Bool)) :=
  acceptPathsAux [] t

/-- Evaluates a conjunction of `(q, dir)` literals against `evalQ` and assignment `x`. -/
def evalLitPath {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool)
    (x : Assignment n) (p : List (Q × Bool)) : Bool :=
  p.all fun pr => evalQ pr.1 x == pr.2

/-- Exact equivalence `acceptPaths.any (evalLitPath evalQ x) = (toMDT evalQ t).eval x` along with
leaf-count, path-length, and query-preservation bounds. -/
theorem acceptPaths_spec {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool) (t : QTree Q) :
    (∀ P, t.AllQueries P → ∀ p ∈ t.acceptPaths, ∀ pr ∈ p, P pr.1) ∧
    t.acceptPaths.length ≤ 2 ^ t.height ∧
    (∀ p ∈ t.acceptPaths, p.length ≤ t.height) ∧
    ∀ x : Assignment n,
      t.acceptPaths.any (evalLitPath evalQ x) = (t.toMDT evalQ).eval x := by
  have haux : ∀ (u : QTree Q) (acc : List (Q × Bool)),
      (∀ P, u.AllQueries P → (∀ pr ∈ acc, P pr.1) →
        ∀ p ∈ acceptPathsAux acc u, ∀ pr ∈ p, P pr.1) ∧
      (acceptPathsAux acc u).length ≤ 2 ^ u.height ∧
      (∀ p ∈ acceptPathsAux acc u, p.length ≤ acc.length + u.height) ∧
      ∀ x : Assignment n,
        (acceptPathsAux acc u).any (evalLitPath evalQ x) =
          (evalLitPath evalQ x acc && (u.toMDT evalQ).eval x) := by
    intro u; induction u with
    | leaf b =>
        intro acc; cases b
        · simp [acceptPathsAux, MDT.eval, toMDT]
        · refine ⟨fun P _ hacc p hp => ?_, by simp [acceptPathsAux, height], fun p hp => ?_, fun x => ?_⟩
          · simp only [acceptPathsAux, List.mem_singleton] at hp; subst hp
            intro pr hpr; exact hacc pr (List.mem_reverse.mp hpr)
          · simp only [acceptPathsAux, List.mem_singleton] at hp; subst hp
            simp [height]
          · simp [acceptPathsAux, evalLitPath, toMDT, MDT.eval]
    | branch q lo hi ilo ihi =>
        intro acc
        have hlo := ilo ((q, false) :: acc)
        have hhi := ihi ((q, true) :: acc)
        refine ⟨fun P ⟨hq, hPl, hPr⟩ hacc p hp => ?_, ?_, fun p hp => ?_, fun x => ?_⟩
        · rcases List.mem_append.mp hp with h | h
          · exact hlo.1 P hPl (fun pr hpr => by
              rcases List.mem_cons.mp hpr with rfl | h' <;> [exact hq; exact hacc _ h']) _ h
          · exact hhi.1 P hPr (fun pr hpr => by
              rcases List.mem_cons.mp hpr with rfl | h' <;> [exact hq; exact hacc _ h']) _ h
        · simp only [acceptPathsAux, List.length_append, height, Nat.pow_add, Nat.pow_one]
          have hp1 : 2 ^ lo.height ≤ 2 ^ max lo.height hi.height :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
          have hp2 : 2 ^ hi.height ≤ 2 ^ max lo.height hi.height :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
          have := hlo.2.1; have := hhi.2.1; omega
        · simp only [acceptPathsAux, List.mem_append] at hp
          rcases hp with h | h
          · have := hlo.2.2.1 p h; simp only [List.length_cons, height] at this ⊢; omega
          · have := hhi.2.2.1 p h; simp only [List.length_cons, height] at this ⊢; omega
        · simp only [acceptPathsAux, List.any_append, hlo.2.2.2 x, hhi.2.2.2 x, evalLitPath,
            List.all_cons, toMDT, MDT.eval]
          cases evalQ q x <;> cases List.all acc (fun pr => evalQ pr.1 x == pr.2) <;> simp
  have h0 := haux t []
  refine ⟨fun P hP => h0.1 P hP (fun _ h => by cases h), h0.2.1, fun p hp => ?_, fun x => ?_⟩
  · have := h0.2.2.1 p hp; simp at this; exact this
  · have he := h0.2.2.2 x; simpa [evalLitPath, acceptPaths] using he

/-- Monotonicity of `QTree.AllQueries` under predicate implication. -/
theorem AllQueries.mono {Q : Type} {P₁ P₂ : Q → Prop} (h : ∀ q, P₁ q → P₂ q) :
    ∀ {t : QTree Q}, t.AllQueries P₁ → t.AllQueries P₂
  | .leaf _, _ => trivial
  | .branch q _ _, ⟨hq, hlo, hhi⟩ => ⟨h q hq, AllQueries.mono h hlo, AllQueries.mono h hhi⟩


/-- Evaluates `(t.toMDT evalQ).eval x = t.eval evalQ x`. -/
theorem toMDT_eval {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool) (t : QTree Q)
    (x : Assignment n) : (t.toMDT evalQ).eval x = t.eval evalQ x := by
  induction t with
  | leaf b => rfl
  | branch q lo hi ihlo ihhi =>
      dsimp only [toMDT, MDT.eval, eval]
      by_cases h : evalQ q x <;> simp [h, ihlo, ihhi]

/-- Flips every Boolean leaf of a `QTree`. -/
def flipLeaves {Q : Type} : QTree Q → QTree Q
  | .leaf b => .leaf !b
  | .branch q lo hi => .branch q (flipLeaves lo) (flipLeaves hi)

/-- Height, leaf-count, query-predicate, and inverted-evaluation specs for `QTree.flipLeaves`. -/
theorem flipLeaves_spec {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool) (t : QTree Q) :
    t.flipLeaves.height = t.height ∧
    t.flipLeaves.leafCount = t.leafCount ∧
    (∀ P, t.flipLeaves.AllQueries P ↔ t.AllQueries P) ∧
    (∀ x, t.flipLeaves.eval evalQ x = !(t.eval evalQ x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · induction t with
    | leaf b => rfl
    | branch q lo hi ihlo ihhi => simp [flipLeaves, height, ihlo, ihhi]
  · induction t with
    | leaf b => rfl
    | branch q lo hi ihlo ihhi => simp [flipLeaves, leafCount, ihlo, ihhi]
  · intro P
    induction t with
    | leaf b => simp [flipLeaves, AllQueries]
    | branch q lo hi ihlo ihhi => simp [flipLeaves, AllQueries, ihlo, ihhi]
  · intro x
    induction t with
    | leaf b => rfl
    | branch q lo hi ihlo ihhi =>
        dsimp only [flipLeaves, eval]
        by_cases h : evalQ q x <;> simp [h, ihlo, ihhi]

/-- Left-to-right list of Boolean leaves of a `QTree`. -/
def leaves {Q : Type} : QTree Q → List Bool
  | .leaf b => [b]
  | .branch _ lo hi => lo.leaves ++ hi.leaves

/-- `t.leaves.length = t.leafCount`. -/
theorem leaves_length {Q : Type} (t : QTree Q) : t.leaves.length = t.leafCount := by
  induction t with
  | leaf b => rfl
  | branch _ lo hi ihlo ihhi => simp [leaves, leafCount, ihlo, ihhi]

/-- Every `QTree` has strictly positive `leafCount`. -/
theorem leafCount_pos {Q : Type} (t : QTree Q) : 0 < t.leafCount := by
  induction t with
  | leaf _ => exact Nat.one_pos
  | branch _ lo hi ihlo ihhi => simp [leafCount]; omega

/-- Zero-based leaf index reached when evaluating `t` on assignment `x`. -/
def leafIdx {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool) : QTree Q → Assignment n → Nat
  | .leaf _, _ => 0
  | .branch q lo hi, x => if evalQ q x then lo.leafCount + hi.leafIdx evalQ x else lo.leafIdx evalQ x

/-- `t.leafIdx evalQ x < t.leafCount` for every assignment `x`. -/
theorem leafIdx_lt {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool) (t : QTree Q)
    (x : Assignment n) : t.leafIdx evalQ x < t.leafCount := by
  induction t with
  | leaf _ => simp [leafIdx, leafCount]
  | branch q lo hi ihlo ihhi =>
      dsimp only [leafIdx, leafCount]
      by_cases h : evalQ q x <;> simp [h] <;> omega

/-- Leaf lookup at `t.leafIdx evalQ x` equals `t.eval evalQ x`. -/
theorem leaves_getElem_leafIdx {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool)
    (t : QTree Q) (x : Assignment n) :
    t.leaves[t.leafIdx evalQ x]'(by rw [leaves_length]; exact leafIdx_lt evalQ t x) =
      t.eval evalQ x := by
  induction t with
  | leaf b => simp [leaves, leafIdx, eval]
  | branch q lo hi ihlo ihhi =>
      dsimp only [leaves, leafIdx, eval]
      by_cases hq : evalQ q x
      · simp only [hq, ↓reduceIte]
        rw [List.getElem_append_right (by rw [leaves_length]; omega)]
        have : lo.leafCount + hi.leafIdx evalQ x - lo.leaves.length = hi.leafIdx evalQ x := by
          rw [leaves_length]; omega
        simpa [this] using ihhi
      · have hqf : evalQ q x = false := Bool.eq_false_iff.mpr hq
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        rw [List.getElem_append_left (by rw [leaves_length]; exact leafIdx_lt evalQ lo x)]
        exact ihlo

/-- Monotonicity of `t.leafIdx evalQ` when every query in `t` is monotone. -/
theorem leafIdx_mono {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool) (t : QTree Q)
    (hm : t.AllQueries fun q => IsMonotoneFn (evalQ q)) {x y : Assignment n}
    (hxy : leVec x y = true) :
    t.leafIdx evalQ x ≤ t.leafIdx evalQ y := by
  induction t with
  | leaf b => simp [leafIdx]
  | branch q lo hi ihlo ihhi =>
      rcases hm with ⟨hq, hlo, hhi⟩
      dsimp only [leafIdx]
      by_cases hx : evalQ q x
      · by_cases hy : evalQ q y
        · simp only [hx, hy, ↓reduceIte]; exact Nat.add_le_add_left (ihhi hhi) _
        · exact absurd (hq x y hxy hx) (by simp [hy])
      · have hxf : evalQ q x = false := Bool.eq_false_iff.mpr hx
        by_cases hy : evalQ q y
        · simp only [hxf, hy, Bool.false_eq_true, ↓reduceIte]
          exact le_trans (le_of_lt (leafIdx_lt evalQ lo x)) (Nat.le_add_right _ _)
        · have hyf : evalQ q y = false := Bool.eq_false_iff.mpr hy
          simp only [hxf, hyf, Bool.false_eq_true, ↓reduceIte]; exact ihlo hlo

/-- Monotone positive DNF over `Q` deciding `k ≤ t.leafIdx evalQ x` without query negations. -/
def qtreePrefixDNF {Q : Type} : QTree Q → Nat → List (List Q)
  | .leaf _, 0 => [[]]
  | .leaf _, _ + 1 => []
  | .branch q lo hi, k =>
      if k = 0 then [[]]
      else if k < lo.leafCount then [q] :: qtreePrefixDNF lo k
      else (qtreePrefixDNF hi (k - lo.leafCount)).map (q :: ·)

/-- Clause-count, clause-width, query-provenance, and exact semantics for `qtreePrefixDNF`. -/
theorem qtreePrefixDNF_spec {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool) (t : QTree Q)
    (P : Q → Prop) (hP : t.AllQueries P) (k : Nat) :
    (qtreePrefixDNF t k).length ≤ t.height + 1 ∧
    (∀ cls ∈ qtreePrefixDNF t k, cls.length ≤ t.height ∧ ∀ q ∈ cls, P q) ∧
    (∀ x : Assignment n,
      (qtreePrefixDNF t k).any (fun cls => cls.all fun q => evalQ q x) =
        decide (k ≤ t.leafIdx evalQ x)) := by
  induction t generalizing k with
  | leaf b =>
      cases k with
      | zero => simp [qtreePrefixDNF, height, leafIdx]
      | succ k' => simp [qtreePrefixDNF, height, leafIdx]
  | branch q lo hi ihlo ihhi =>
      rcases hP with ⟨hqP, hloP, hhiP⟩
      by_cases hk0 : k = 0
      · subst hk0; simp [qtreePrefixDNF, height, leafIdx]
      · by_cases hkl : k < lo.leafCount
        · obtain ⟨hlen, hcls, hev⟩ := ihlo hloP k
          refine ⟨?_, ?_, fun x => ?_⟩
          · simp only [qtreePrefixDNF, hk0, ↓reduceIte, hkl, List.length_cons, height]; omega
          · intro cls hc
            simp only [qtreePrefixDNF, hk0, ↓reduceIte, hkl, List.mem_cons] at hc
            rcases hc with rfl | hc'
            · simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
                height]
              exact ⟨by omega, fun q' hq' => hq' ▸ hqP⟩
            · exact ⟨le_trans (hcls cls hc').1 (by simp [height]; omega), (hcls cls hc').2⟩
          · simp only [qtreePrefixDNF, hk0, ↓reduceIte, hkl, List.any_cons, List.all_cons,
              List.all_nil, Bool.and_true, hev, leafIdx]
            by_cases hqx : evalQ q x
            · simp only [hqx, ↓reduceIte, Bool.true_or]
              exact (decide_eq_true (by omega : k ≤ lo.leafCount + hi.leafIdx evalQ x)).symm
            · have hqf : evalQ q x = false := Bool.eq_false_iff.mpr hqx
              simp [hqf]
        · obtain ⟨hlen, hcls, hev⟩ := ihhi hhiP (k - lo.leafCount)
          refine ⟨?_, ?_, fun x => ?_⟩
          · simp only [qtreePrefixDNF, hk0, ↓reduceIte, hkl, List.length_map, height]; omega
          · intro cls hc
            simp only [qtreePrefixDNF, hk0, ↓reduceIte, hkl, List.mem_map] at hc
            obtain ⟨c, hc', rfl⟩ := hc
            refine ⟨?_, ?_⟩
            · simp only [List.length_cons, height]
              have hcl := Nat.le_trans (hcls c hc').1 (Nat.le_max_right lo.height hi.height)
              omega
            · intro q' hq'
              rcases List.mem_cons.mp hq' with rfl | hq''
              · exact hqP
              · exact (hcls c hc').2 q' hq''
          · simp only [qtreePrefixDNF, hk0, ↓reduceIte, hkl, List.any_map, leafIdx]
            by_cases hqx : evalQ q x
            · have hsimp : (List.any (qtreePrefixDNF hi (k - lo.leafCount))
                  ((fun cls => cls.all fun q => evalQ q x) ∘ fun x_1 => q :: x_1)) =
                  (qtreePrefixDNF hi (k - lo.leafCount)).any (fun cls => cls.all fun q => evalQ q x) := by
                congr 1; funext cls; simp [hqx]
              rw [hsimp, hev x]; simp only [hqx, ↓reduceIte]
              by_cases hle : k - lo.leafCount ≤ hi.leafIdx evalQ x
              · simp [hle, show k ≤ lo.leafCount + hi.leafIdx evalQ x by omega]
              · simp [hle, show ¬ (k ≤ lo.leafCount + hi.leafIdx evalQ x) by omega]
            · have hqf : evalQ q x = false := Bool.eq_false_iff.mpr hqx
              have hlt_lo := leafIdx_lt evalQ lo x
              have hnot : ¬ (k ≤ leafIdx evalQ lo x) := by omega
              simp [hqf, hnot]

end QTree

/-- Balanced binary-search `QTree` finding the step boundary of an even-length `IsBoundaryChain`. -/
def bsearchBoundaryQTree {Q : Type} (fs : List Q) (dflt : Q) (lo len : Nat) : QTree Q :=
  if h : len = 0 then .leaf (decide (lo % 2 = 1))
  else
    let mid := len / 2
    .branch (fs.getD (lo + mid) dflt)
      (bsearchBoundaryQTree fs dflt (lo + mid + 1) (len - mid - 1))
      (bsearchBoundaryQTree fs dflt lo mid)
termination_by len
decreasing_by all_goals omega

/-- Correctness, query provenance, and logarithmic height `≤ Nat.clog 2 (fs.length + 1)`
for `bsearchBoundaryQTree`. -/
theorem bsearchBoundaryQTree_spec {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool)
    (fs : List Q) (dflt : Q) (heven : fs.length % 2 = 0)
    (hbc : IsBoundaryChain (fs.map evalQ)) :
    let t := bsearchBoundaryQTree fs dflt 0 fs.length
    t.height ≤ Nat.clog 2 (fs.length + 1) ∧
    t.AllQueries (fun q => q ∈ fs) ∧
    ∀ x : Assignment n, (t.toMDT evalQ).eval x = evalBoundaryDNF (fs.map evalQ) x := by
  have hheight : ∀ (k lo len : Nat), len < 2 ^ k → (bsearchBoundaryQTree fs dflt lo len).height ≤ k := by
    intro k; induction k with
    | zero =>
        intro lo len hlt
        have h0 : len = 0 := by omega
        subst h0; simp [bsearchBoundaryQTree, QTree.height]
    | succ k ih =>
        intro lo len hlt
        by_cases h0 : len = 0
        · rw [bsearchBoundaryQTree]; simp [h0, QTree.height]
        · rw [bsearchBoundaryQTree]; simp only [h0, ↓reduceDIte, QTree.height]
          rw [Nat.pow_succ] at hlt
          have h1 := ih lo (len / 2) (by omega)
          have h2 := ih (lo + len / 2 + 1) (len - len / 2 - 1) (by omega)
          omega
  have hqueries : ∀ (len lo : Nat), lo + len ≤ fs.length →
      (bsearchBoundaryQTree fs dflt lo len).AllQueries (fun q => q ∈ fs) := by
    intro len; induction len using Nat.strong_induction_on with
    | h len ih =>
        intro lo hbd
        by_cases h0 : len = 0
        · rw [bsearchBoundaryQTree]; simp [h0, QTree.AllQueries]
        · rw [bsearchBoundaryQTree]; simp only [h0, ↓reduceDIte, QTree.AllQueries]
          refine ⟨?_, ih (len - len / 2 - 1) (by omega) (lo + len / 2 + 1) (by omega),
            ih (len / 2) (by omega) lo (by omega)⟩
          have hidx : lo + len / 2 < fs.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          exact List.getElem_mem hidx
  have heval_aux : ∀ (len lo : Nat) (x : Assignment n),
      lo + len ≤ fs.length →
      (∀ i, i < lo → ∀ hi : i < fs.length, evalQ (fs[i]'hi) x = false) →
      (∀ i, lo + len ≤ i → ∀ hi : i < fs.length, evalQ (fs[i]'hi) x = true) →
      ∃ k₀, lo ≤ k₀ ∧ k₀ ≤ lo + len ∧
        (∀ i, i < fs.length → ∀ hi : i < fs.length, evalQ (fs[i]'hi) x = decide (k₀ ≤ i)) ∧
        ((bsearchBoundaryQTree fs dflt lo len).toMDT evalQ).eval x = decide (k₀ % 2 = 1) := by
    intro len; induction len using Nat.strong_induction_on with
    | h len ih =>
        intro lo x hbd hpre hsuf
        by_cases h0 : len = 0
        · rw [bsearchBoundaryQTree]; simp only [h0, ↓reduceDIte, QTree.toMDT, MDT.eval]
          refine ⟨lo, le_refl _, by omega, fun i _ hi => ?_, rfl⟩
          by_cases hlt : i < lo
          · simp [hpre i hlt hi, show ¬ lo ≤ i by omega]
          · simp [hsuf i (by omega) hi, show lo ≤ i by omega]
        · have hidx : lo + len / 2 < fs.length := by omega
          have hget : fs.getD (lo + len / 2) dflt = fs[lo + len / 2]'hidx := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          cases hmid : evalQ (fs[lo + len / 2]'hidx) x with
          | false =>
              have hpre' : ∀ i, i < lo + len / 2 + 1 → ∀ hi : i < fs.length,
                  evalQ (fs[i]'hi) x = false := by
                intro i hi1 hi
                by_contra ht
                let mfs := fs.map evalQ
                have htr : (mfs[i]'(by simp [mfs, hi])) x = true := by
                  simpa [mfs] using Bool.eq_true_of_not_eq_false ht
                have himp := AJS23MonotoneDecisionTreeCore.isBoundaryChain_imp_of_le hbc
                  (i := i) (j := lo + len / 2) (by simp [hi]) (by simp [hidx])
                  (by omega) x htr
                simp only [List.getElem_map] at himp
                rw [himp] at hmid; cases hmid
              obtain ⟨k₀, hk1, hk2, hpart, hev⟩ :=
                ih (len - len / 2 - 1) (by omega) (lo + len / 2 + 1) x (by omega) hpre'
                  (fun i hi1 hi => hsuf i (by omega) hi)
              refine ⟨k₀, by omega, by omega, hpart, ?_⟩
              rw [bsearchBoundaryQTree]
              simp only [h0, ↓reduceDIte, QTree.toMDT, MDT.eval, hget, hmid,
                Bool.false_eq_true, ↓reduceIte]
              exact hev
          | true =>
              have hsuf' : ∀ i, lo + len / 2 ≤ i → ∀ hi : i < fs.length,
                  evalQ (fs[i]'hi) x = true := by
                intro i hi1 hi
                let mfs := fs.map evalQ
                have htr : (mfs[lo + len / 2]'(by simp [mfs, hidx])) x = true := by
                  simpa [mfs] using hmid
                have himp := AJS23MonotoneDecisionTreeCore.isBoundaryChain_imp_of_le hbc
                  (i := lo + len / 2) (j := i) (by simp [hidx]) (by simp [hi]) hi1 x htr
                simpa [mfs] using himp
              obtain ⟨k₀, hk1, hk2, hpart, hev⟩ :=
                ih (len / 2) (by omega) lo x (by omega) hpre hsuf'
              refine ⟨k₀, hk1, by omega, hpart, ?_⟩
              rw [bsearchBoundaryQTree]
              simp only [h0, ↓reduceDIte, QTree.toMDT, MDT.eval, hget, hmid, ↓reduceIte]
              exact hev
  refine ⟨hheight (Nat.clog 2 (fs.length + 1)) 0 fs.length
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _)),
    hqueries fs.length 0 (by omega), fun x => ?_⟩
  obtain ⟨k₀, hk0_lo, hk0_hi, hpart, hev⟩ :=
    heval_aux fs.length 0 x (by omega) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ h1 hi => False.elim (by omega))
  rw [hev]
  have hdbf : ∀ (t : Nat) (gs : List (Assignment n → Bool)) (k₀ : Nat),
      gs.length = 2 * t → k₀ ≤ gs.length →
      (∀ i (hi : i < gs.length), gs[i] x = decide (k₀ ≤ i)) →
      evalBoundaryDNF gs x = decide (k₀ % 2 = 1) := by
    intro t; induction t with
    | zero =>
        intro gs k₀ hl hle _
        have : k₀ = 0 := by omega
        subst this; cases gs with | nil => rfl | cons _ _ => simp at hl
    | succ t iht =>
        intro gs k₀ hl hle hpt
        match gs with
        | [] => simp at hl
        | [_] => simp at hl; omega
        | g0 :: g1 :: rest =>
            have hg0 : g0 x = decide (k₀ ≤ 0) := by
              have h := hpt 0 (by simp); simpa using h
            have hg1 : g1 x = decide (k₀ ≤ 1) := by
              have h := hpt 1 (by simp); simpa using h
            dsimp only [evalBoundaryDNF]
            by_cases hk2 : k₀ < 2
            · have hk_cases : k₀ = 0 ∨ k₀ = 1 := by omega
              rcases hk_cases with rfl | rfl
              · simp only [hg0, hg1, Nat.le_refl, decide_true, Bool.not_true, Bool.false_and,
                  Bool.false_or, Nat.zero_mod]
                have := iht rest 0 (by simp at hl; omega) (Nat.zero_le _) fun i hi => by
                  have := hpt (i + 2) (by simp at hi ⊢; omega); simpa using this
                simpa using this
              · simp [hg0, hg1]
            · have hrest_pt : ∀ i (hi : i < rest.length), rest[i] x = decide (k₀ - 2 ≤ i) := fun i hi => by
                have h := hpt (i + 2) (by simp at hi ⊢; omega)
                have hk_eq : decide (k₀ ≤ i + 2) = decide (k₀ - 2 ≤ i) :=
                  Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
                rw [← hk_eq]
                simpa using h
              have := iht rest (k₀ - 2) (by simp at hl; omega) (by simp at hle; omega) hrest_pt
              have hf0 : decide (k₀ ≤ 0) = false := decide_eq_false (by omega)
              have hf1 : decide (k₀ ≤ 1) = false := decide_eq_false (by omega)
              rw [hg0, hg1, hf0, hf1]
              simp [this, show (k₀ - 2) % 2 = k₀ % 2 by omega]
  exact (hdbf (fs.length / 2) (fs.map evalQ) k₀ (by simp; omega) (by simp; omega)
    fun i hi => by simp only [List.getElem_map]; exact hpart i (by simpa using hi) _).symm


/-- Bounds `Nat.clog 2 (2 * (n + 1) + 1) ≤ Nat.clog 2 (n + 2) + 1`. -/
theorem clog_two_two_mul_add_three (n : Nat) :
    Nat.clog 2 (2 * (n + 1) + 1) ≤ Nat.clog 2 (n + 2) + 1 := by
  have hpow : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) (n + 2)
  have hle : 2 * (n + 1) + 1 ≤ 2 ^ (Nat.clog 2 (n + 2) + 1) := by
    rw [Nat.pow_succ]; omega
  exact (Nat.clog_le_iff_le_pow (b := 2) (by decide : 1 < 2)).mpr hle

/-- Sum of path lengths in a list of weighted paths with uniform bound `H`. -/
theorem sum_pair_path_lengths_le {α β : Type} (l : List (List α × β)) (H : Nat)
    (hl : ∀ pw ∈ l, pw.1.length ≤ H) :
    (l.map (·.1.length)).sum ≤ l.length * H := by
  induction l with
  | nil => simp
  | cons pw rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hl pw List.mem_cons_self
      have h2 := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      omega

/-- Elementary polynomial product identity `(a * b^e1) * (c * b^e2) = (a * c) * b^(e1 + e2)`. -/
theorem poly_mul_eq (b a c e1 e2 : Nat) :
    (a * b ^ e1) * (c * b ^ e2) = (a * c) * b ^ (e1 + e2) := by
  calc
    (a * b ^ e1) * (c * b ^ e2)
      = a * (c * (b ^ e1 * b ^ e2)) := by rw [Nat.mul_assoc, Nat.mul_left_comm (b ^ e1)]
    _ = (a * c) * b ^ (e1 + e2) := by rw [← Nat.mul_assoc, Nat.pow_add]

/-- Elementary additive polynomial step `1 + A * (n + 2) ^ e ≤ (1 + A) * (n + 2) ^ e`. -/
theorem one_add_poly_le (n A e : Nat) :
    1 + A * (n + 2) ^ e ≤ (1 + A) * (n + 2) ^ e := by
  have hp : 1 ≤ (n + 2) ^ e := Nat.pow_pos (by omega)
  rw [Nat.add_mul, Nat.one_mul]; omega


/-- Shared evaluation equivalence for signed literal lists compiled with a negation combinator. -/
theorem eval_lits_eq {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool)
    (negFn : Q → Q) (hneg : ∀ q x, evalQ (negFn q) x = !evalQ q x)
    (x : Assignment n) (p : List (Q × Bool)) :
    (p.map fun pr => if pr.2 then pr.1 else negFn pr.1).all (fun q => evalQ q x) =
    QTree.evalLitPath evalQ x p := by
  dsimp only [QTree.evalLitPath]
  rw [List.all_map]
  induction p with
  | nil => rfl
  | cons pr rs ih =>
      rw [List.all_cons, List.all_cons]
      dsimp only [Function.comp_def] at ih ⊢
      rw [ih]; congr 1
      cases pr.2 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hneg]
          cases evalQ pr.1 x <;> rfl
      | true =>
          simp only [↓reduceIte]
          cases evalQ pr.1 x <;> rfl


/-- A single term-decision-list rule `(term, answer)`, where `term` is a conjunction of signed
literal checks `(idx, polarity)` against the input word. -/
abbrev TDLRule := List (Nat × Bool) × Bool

/-- **Term Decision List (`TDL`):**
Sequential list of conjunction rules `clauses` followed by a default Boolean output `dflt`
(`AJS23 §8.3`). -/
structure TermDL where
  -- Ordered sequence of `(conjunction, label)` decision-list rules.
  clauses : List TDLRule
  -- Default Boolean output returned when no rule conjunction holds.
  dflt : Bool

/-- Evaluates a conjunction of signed input literals on word `w`. -/
def evalTDLTerm (term : List (Nat × Bool)) (w : List Bool) : Bool :=
  term.all fun p => w.getD p.1 false == p.2

/-- Recursively evaluates a list of `TDLRule`s with default output `dflt` on word `w`. -/
def evalTDLRules : List TDLRule → Bool → List Bool → Bool
  | [], dflt, _ => dflt
  | (term, ans) :: rest, dflt, w => if evalTDLTerm term w then ans else evalTDLRules rest dflt w

/-- Evaluates a `TermDL` on word `w`. -/
def TermDL.eval (L : TermDL) (w : List Bool) : Bool :=
  evalTDLRules L.clauses L.dflt w


/-- Semantic characterization of sequential `evalTDLRules` by first matching clause. -/
theorem evalTDLRules_iff (clauses : List TDLRule) (dflt : Bool) (w : List Bool) :
    evalTDLRules clauses dflt w = true ↔
      (∃ (k : Nat) (hk : k < clauses.length), evalTDLTerm (clauses[k]'hk).1 w = true ∧
        (clauses[k]'hk).2 = true ∧
        ∀ (j : Nat) (hj : j < k), evalTDLTerm (clauses[j]'(by omega)).1 w = false) ∨
      (dflt = true ∧
        ∀ (j : Nat) (hj : j < clauses.length), evalTDLTerm (clauses[j]'hj).1 w = false) := by
  induction clauses with
  | nil =>
      simp only [evalTDLRules, List.length_nil]
      constructor
      · intro hd; exact Or.inr ⟨hd, fun _ hj => by omega⟩
      · rintro (⟨k, hk, _⟩ | ⟨hd, _⟩)
        · omega
        · exact hd
  | cons r rs ih =>
      obtain ⟨term, ans⟩ := r
      dsimp only [evalTDLRules]
      by_cases ht : evalTDLTerm term w = true
      · simp only [ht, ↓reduceIte, List.length_cons]
        constructor
        · intro ha; refine Or.inl ⟨0, Nat.zero_lt_succ _, ht, ha, fun _ hj => by omega⟩
        · rintro (⟨k, hk, hkt, hka, hprev⟩ | ⟨_, hnone⟩)
          · cases k with
            | zero => exact hka
            | succ k' => exact absurd (hprev 0 (Nat.zero_lt_succ _)) (by simp [ht])
          · exact absurd (hnone 0 (Nat.zero_lt_succ _)) (by simp [ht])
      · have htf : evalTDLTerm term w = false := Bool.eq_false_iff.mpr ht
        simp only [ht, Bool.false_eq_true, ↓reduceIte, ih, List.length_cons]
        constructor
        · rintro (⟨k, hk, hkt, hka, hprev⟩ | ⟨hd, hnone⟩)
          · refine Or.inl ⟨k + 1, by omega, hkt, hka, fun j hj => ?_⟩
            cases j with
            | zero => exact htf
            | succ j' => exact hprev j' (by omega)
          · refine Or.inr ⟨hd, fun j hj => ?_⟩
            cases j with
            | zero => exact htf
            | succ j' => exact hnone j' (by omega)
        · rintro (⟨k, hk, hkt, hka, hprev⟩ | ⟨hd, hnone⟩)
          · cases k with
            | zero => exact absurd hkt (by simp [htf])
            | succ k' => exact Or.inl ⟨k', by omega, hkt, hka, fun j hj => hprev (j + 1) (by omega)⟩
          · exact Or.inr ⟨hd, fun j hj => hnone (j + 1) (by omega)⟩

/-- Bernoulli inequality `(1 - k * p) ≤ (1 - p)^k` on `ℚ` for `0 ≤ p ≤ 1`. -/
theorem one_sub_mul_le_pow_rat (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ k : Nat, 1 - (k : ℚ) * p ≤ (1 - p) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := one_sub_mul_le_pow_rat p hp0 hp1 k
      have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp1)
      have hdrop : 1 - ((k + 1 : Nat) : ℚ) * p ≤ (1 - (k : ℚ) * p) * (1 - p) := by
        have : 0 ≤ (k : ℚ) * p * p := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hp0) hp0
        push_cast; linarith
      exact le_trans hdrop (by simpa [pow_succ] using hmul)

/-- Exponential dominance `2 * (40 * h + 5) < 2^h` for all `h ≥ 15`. -/
theorem two_mul_add_lt_pow2 (h : Nat) (hh : 15 ≤ h) : 2 * (40 * h + 5) < 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h _ ih => rw [Nat.pow_succ]; omega

/-- Ceiling-division interval and product bounds for `k = ⌈m / c⌉` with `0 < m, c`. -/
theorem div_ceil_bounds (m c : Nat) (hm : 0 < m) (hc : 0 < c) :
    let k := (m + c - 1) / c
    0 < k ∧ k ≤ m ∧ (k - 1) * c < m ∧ m ≤ k * c ∧ k * min m c ≤ 2 * m := by
  have hd : ((m + c - 1) / c) * c + (m + c - 1) % c = m + c - 1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (m + c - 1) c
  have hmod := Nat.mod_lt (m + c - 1) hc
  have hk0 : 0 < (m + c - 1) / c := Nat.div_pos (by omega) hc
  have hkm : (m + c - 1) / c ≤ m := by
    have : m ≤ m * c := Nat.le_mul_of_pos_right m hc
    have h2 : (m + c - 1) / c * c < (m + 1) * c := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h2)
  have hsub : ((m + c - 1) / c - 1) * c + c = (m + c - 1) / c * c := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left c hk0)]
  have hprod : (m + c - 1) / c * min m c ≤ 2 * m := by
    by_cases hmc : m ≤ c
    · have hk1 : (m + c - 1) / c = 1 := by
        by_contra hne; have : 2 * c ≤ (m + c - 1) / c * c := Nat.mul_le_mul_right c (by omega); omega
      rw [hk1, Nat.one_mul, min_eq_left hmc]; omega
    · rw [min_eq_right (by omega : c ≤ m)]; omega
  exact ⟨hk0, hkm, by omega, by omega, hprod⟩

/-- In-bounds `List.getD` belongs to the list. -/
theorem getD_mem_of_lt (l : List Nat) (i d : Nat) (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- Congruence for `QTree.leafIdx` under pointwise-equivalent evaluators. -/
theorem qtree_leafIdx_congr {Q : Type} {n : Nat} (e₁ e₂ : Q → Assignment n → Bool)
    (P : Q → Prop) (t : QTree Q) (ht : t.AllQueries P)
    (heq : ∀ q, P q → ∀ x, e₁ q x = e₂ q x) (x : Assignment n) :
    t.leafIdx e₁ x = t.leafIdx e₂ x := by
  induction t with
  | leaf _ => rfl
  | branch q lo hi ihlo ihhi =>
      rcases ht with ⟨hq, hlo, hhi⟩; dsimp only [QTree.leafIdx]; rw [heq q hq x]
      by_cases h : e₂ q x <;> simp [h, ihlo hlo, ihhi hhi]

/-- Linear bound `h + 1 ≤ 2^h`. -/
theorem nat_add_one_le_pow_two : ∀ h : Nat, h + 1 ≤ 2 ^ h
  | 0 => by decide
  | h + 1 => by have := nat_add_one_le_pow_two h; rw [Nat.pow_succ]; omega

/-- Upper bound `2^(clog 2 m) ≤ 2 * m` for `m > 1`. -/
theorem pow_clog_two_le_two_mul (m : Nat) (hm : 1 < m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  have hc : 0 < Nat.clog 2 m := Nat.clog_pos (by decide : 1 < 2) hm
  have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
    by_contra hge
    have := (Nat.clog_le_iff_le_pow (b := 2) (by decide : 1 < 2)).mpr (by omega : m ≤ 2 ^ (Nat.clog 2 m - 1))
    omega
  rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, Nat.pow_succ]; omega

/-- Leaf count bound `t.leafCount ≤ 2 ^ t.height` for any `QTree`. -/
theorem qtree_leafCount_le_pow_height {Q : Type} : ∀ (t : QTree Q), t.leafCount ≤ 2 ^ t.height
  | .leaf _ => by simp [QTree.leafCount, QTree.height]
  | .branch _ lo hi => by
      have h1 := qtree_leafCount_le_pow_height lo; have h2 := qtree_leafCount_le_pow_height hi
      have hp1 : 2 ^ lo.height ≤ 2 ^ max lo.height hi.height := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have hp2 : 2 ^ hi.height ≤ 2 ^ max lo.height hi.height := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      simp only [QTree.leafCount, QTree.height]; rw [Nat.add_comm 1 (max lo.height hi.height), Nat.pow_succ]; omega

/-- Congruence for DNF-style `any / all` evaluation on bounded elements. -/
theorem any_all_congr {α : Type} (dnf : List (List α)) (P : α → Prop)
    (f g : α → Bool) (hdnf : ∀ cls ∈ dnf, ∀ v ∈ cls, P v)
    (heq : ∀ v, P v → f v = g v) :
    dnf.any (fun cls => cls.all f) = dnf.any (fun cls => cls.all g) := by
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.all_eq_true]
  exact ⟨fun ⟨c, hc, hcf⟩ => ⟨c, hc, fun v hv => by rw [← heq v (hdnf c hc v hv)]; exact hcf v hv⟩,
    fun ⟨c, hc, hcg⟩ => ⟨c, hc, fun v hv => by rw [heq v (hdnf c hc v hv)]; exact hcg v hv⟩⟩

/-- Branching base bound `CM * 2^(eM * m₂) ≤ (2 + 2^((p * m₂)/q))^(clog 2 CM + 2*q*eM + 1)`. -/
theorem pow_r_ge_CM_mul (CM eM q p m₂ : Nat) (hq : 0 < q) (hp : 0 < p) :
    let b := 2 + 2 ^ ((p * m₂) / q)
    let r := Nat.clog 2 CM + 2 * q * eM + 1
    CM * 2 ^ (eM * m₂) ≤ b ^ r := by
  intro b r
  have hb2 : 2 ≤ b := Nat.le_add_right _ _
  have hbp : 2 ^ ((p * m₂) / q) ≤ b := Nat.le_add_left _ _
  have hCM : CM ≤ b ^ Nat.clog 2 CM := le_trans (Nat.le_pow_clog (by decide) CM) (Nat.pow_le_pow_left hb2 _)
  have hexp : 2 ^ (eM * m₂) ≤ b ^ (2 * q * eM) := by
    by_cases hlt : p * m₂ < q
    · have : m₂ < q := by nlinarith [hp]
      exact le_trans (Nat.pow_le_pow_right (by decide) (by nlinarith)) (Nat.pow_le_pow_left hb2 _)
    · have hdiv : 1 ≤ (p * m₂) / q := Nat.div_pos (by omega) hq
      have hdm : q * ((p * m₂) / q) + (p * m₂) % q = p * m₂ := Nat.div_add_mod (p * m₂) q
      have hmod := Nat.mod_lt (p * m₂) hq
      calc 2 ^ (eM * m₂) ≤ 2 ^ (eM * (2 * q * ((p * m₂) / q))) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left eM (by nlinarith [hp]))
        _ = (2 ^ ((p * m₂) / q)) ^ (2 * q * eM) := by rw [← Nat.pow_mul]; congr 1; ring
        _ ≤ b ^ (2 * q * eM) := Nat.pow_le_pow_left hbp _
  calc CM * 2 ^ (eM * m₂) ≤ b ^ Nat.clog 2 CM * b ^ (2 * q * eM) := Nat.mul_le_mul hCM hexp
    _ = b ^ (Nat.clog 2 CM + 2 * q * eM) := (Nat.pow_add _ _ _).symm
    _ ≤ b ^ r := Nat.pow_le_pow_right (by omega) (by dsimp only [r]; omega)

/-- Linear negation-count bound `r * (b + 1) + 1 ≤ (2 * r + 1) * b` for `1 ≤ b`. -/
theorem inv_neg_mul_le (r b : Nat) (hb : 1 ≤ b) : r * (b + 1) + 1 ≤ (2 * r + 1) * b := by nlinarith

/-- Size-coefficient sum bound `B*R + 1 + B + B^2 + (8*r+1)*(2*B) + B + 1 ≤ ...` for `1 ≤ B`. -/
theorem coef_sum_le (B R r : Nat) (hB : 1 ≤ B) :
    B * R + 1 + B + B ^ 2 + (8 * r + 1) * (2 * B) + B + 1 ≤
      B * R + 2 * B + 2 * B ^ 2 + (8 * r + 1) * (2 * B) + 3 := by
  have : B ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right B hB
  omega


end OffloadedDecisionTreeUtils

end PNP.AJS23MonotoneDecisionTreeCore
