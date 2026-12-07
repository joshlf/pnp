/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SelfReduciblePSPACE

/-!
# Games Against Nature & Stochastic Satisfiability Core (`PNP.Papa85StochasticGameCore`)

This module formalizes the foundational mathematical model of Christos H. Papadimitriou,
*Games against nature* (*Journal of Computer and System Sciences* 31(2):288–301, October 1985,
`doi:10.1016/0022-0000(85)90045-5`):

1. **Finite-Horizon Games Against Nature (`GMode`, `StochasticGame`, `WeightedGame`):**
   - Alternating configurations with existential maximizing nodes (`GMode.exist`), uniform random
     chance nodes (`GMode.nature`), and terminal winning/losing states (`GMode.win`, `GMode.lose`).
   - Exact rational Bellman value function `StochasticGame.val : ℕ → C → ℚ`, bounds in `[0, 1]`,
     Bellman optimality equations, explicit strategy evaluation `evalStrategy`, and constructive
     optimal strategy extraction `optStrategy` proving `val` equals the exact supremum (achieved
     maximum) over all finite-horizon strategies.
   - General weighted finite-fanout games `WeightedGame` with rational probability distributions
     `ValidDist`, probability-shift monotonicity, and zero-loss embedding of uniform games.
2. **Concrete Stochastic Satisfiability (`SQuant`, `WSQuant`, `ssatValue`, `ssatScaledVal`):**
   - Prenex stochastic Boolean formulas over `PNP.FiniteSearch.Formula` with existential (`∃`) and
     uniform random (`R`, probability `1/2`) quantifiers, plus rational-weighted `WSQuant`
     quantifiers with exact Lipschitz continuity in the chance weights.
   - Exact integer-scaled dyadic counter `ssatScaledVal : (qs : List SQuant) → Formula qs.length → ℕ`
     satisfying `ssatValue qs f = (ssatScaledVal qs f : ℚ) / 2 ^ (randCount qs)`, giving exact
     integer arithmetic characterizations of threshold decisions `SSAT_gt θ` and `SSAT_ge θ`.
   - Exact equivalence between `ssatValue` and `ssatGame.val`, plus explicit `SSAT` strategy
     optimality.
3. **Deterministic `QBF` Embedding (`qbfQuantToSQuant`):**
   - Replacing every `∀` quantifier in a prenex `QBF` by a uniform random `R` quantifier yields
     `evalQBF qs f = true ↔ ssatValue (qbfQuantToSQuant qs) f = 1` and a sharp gap: whenever
     `evalQBF qs f = false`, `ssatValue (qbfQuantToSQuant qs) f ≤ 1 - 1 / 2 ^ r`, where `r` is the
     number of `∀` quantifiers.

**Scope.** All winning probabilities are exact rationals (`ℚ`) or integer-scaled dyadic numerators
(`ℕ`); no floating-point approximation is used.
-/

namespace PNP.Papa85StochasticGameCore

open PNP.FiniteSearch
open PNP.SelfReduciblePSPACE

/-! ## Section 1: Exact Rational List Max, Sum, and Average -/

/-- Maximum of a list of rationals, defaulting to `0` on the empty list. -/
def listMaxQ : List ℚ → ℚ
  | [] => 0
  | [x] => x
  | x :: y :: rest => max x (listMaxQ (y :: rest))

/-- Exact rational sum of a list of rationals. -/
def listSumQ : List ℚ → ℚ
  | [] => 0
  | x :: rest => x + listSumQ rest

/-- Uniform rational average of a list of rationals, defaulting to `0` on the empty list. -/
def listAvgQ (xs : List ℚ) : ℚ :=
  if xs.length = 0 then 0 else listSumQ xs / (xs.length : ℚ)

/-- `listMaxQ` of a two-element list is `max x y`. -/
@[simp] theorem listMaxQ_pair (x y : ℚ) : listMaxQ [x, y] = max x y := rfl

/-- `listSumQ` of a two-element list is `x + y`. -/
@[simp] theorem listSumQ_pair (x y : ℚ) : listSumQ [x, y] = x + y := by
  simp [listSumQ]

/-- `listAvgQ` of a two-element list is `(x + y) / 2`. -/
@[simp] theorem listAvgQ_pair (x y : ℚ) : listAvgQ [x, y] = (x + y) / 2 := by
  simp [listAvgQ, listSumQ]

/-- Every element of a list is bounded above by `listMaxQ`. -/
theorem le_listMaxQ_of_mem {xs : List ℚ} {x : ℚ} (hx : x ∈ xs) : x ≤ listMaxQ xs := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
      cases tl with
      | nil =>
          simp only [List.mem_singleton] at hx
          subst hx
          exact le_refl _
      | cons b rest =>
          simp only [listMaxQ]
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact le_max_left _ _
          · exact le_trans (ih hmem) (le_max_right _ _)

/-- If `0 ≤ b` and every element of `xs` is at most `b`, then `listMaxQ xs ≤ b`. -/
theorem listMaxQ_le {xs : List ℚ} {b : ℚ} (hb : 0 ≤ b) (h : ∀ x ∈ xs, x ≤ b) :
    listMaxQ xs ≤ b := by
  induction xs with
  | nil => exact hb
  | cons a tl ih =>
      cases tl with
      | nil => exact h a (List.mem_cons_self ..)
      | cons c rest =>
          simp only [listMaxQ]
          exact max_le (h a (List.mem_cons_self ..))
            (ih (fun y hy => h y (List.mem_cons_of_mem a hy)))

/-- If every element of `xs` is nonnegative, then `0 ≤ listMaxQ xs`. -/
theorem listMaxQ_nonneg {xs : List ℚ} (h : ∀ x ∈ xs, (0 : ℚ) ≤ x) : 0 ≤ listMaxQ xs := by
  cases xs with
  | nil => exact le_refl 0
  | cons a tl => exact le_trans (h a (List.mem_cons_self ..)) (le_listMaxQ_of_mem (List.mem_cons_self ..))

/-- Every nonempty list attains `listMaxQ` at some valid index. -/
theorem exists_index_listMaxQ {xs : List ℚ} (hne : xs ≠ []) :
    ∃ i : ℕ, i < xs.length ∧ xs[i]? = some (listMaxQ xs) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
      cases tl with
      | nil => exact ⟨0, by simp, rfl⟩
      | cons b rest =>
          obtain ⟨j, hj, hget⟩ := ih (List.cons_ne_nil b rest)
          simp only [listMaxQ]
          by_cases hle : listMaxQ (b :: rest) ≤ a
          · refine ⟨0, by simp, ?_⟩
            simp [max_eq_left hle]
          · refine ⟨j + 1, by simp only [List.length_cons] at hj ⊢; omega, ?_⟩
            have hlt : a ≤ listMaxQ (b :: rest) := le_of_not_ge hle
            simpa [max_eq_right hlt] using hget

/-- Constructive argmax index of a list of rationals (returns `0` on `[]`). -/
def listArgMaxQ : List ℚ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
      if listMaxQ (y :: rest) ≤ x then 0 else listArgMaxQ (y :: rest) + 1

/-- `listArgMaxQ` returns a valid index for every nonempty list. -/
theorem listArgMaxQ_lt {xs : List ℚ} (hne : xs ≠ []) : listArgMaxQ xs < xs.length := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
      cases tl with
      | nil => simp [listArgMaxQ]
      | cons b rest =>
          have hlt := ih (List.cons_ne_nil b rest)
          simp only [listArgMaxQ]
          split_ifs
          · simp
          · simp only [List.length_cons] at hlt ⊢; omega

/-- Indexing a nonempty list at `listArgMaxQ xs` yields `listMaxQ xs`. -/
theorem getElem?_listArgMaxQ {xs : List ℚ} (hne : xs ≠ []) :
    xs[listArgMaxQ xs]? = some (listMaxQ xs) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
      cases tl with
      | nil => simp [listArgMaxQ, listMaxQ]
      | cons b rest =>
          have hget := ih (List.cons_ne_nil b rest)
          simp only [listArgMaxQ, listMaxQ]
          split_ifs with hle
          · simp [max_eq_left hle]
          · have hlt : a ≤ listMaxQ (b :: rest) := le_of_not_ge hle
            simpa [max_eq_right hlt] using hget

/-- If every element of `xs` is nonnegative, then `0 ≤ listSumQ xs`. -/
theorem listSumQ_nonneg {xs : List ℚ} (h : ∀ x ∈ xs, (0 : ℚ) ≤ x) : 0 ≤ listSumQ xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons a tl ih =>
      simp only [listSumQ]
      exact add_nonneg (h a (List.mem_cons_self ..))
        (ih (fun y hy => h y (List.mem_cons_of_mem a hy)))

/-- If every element of `xs` is at most `b`, then `listSumQ xs ≤ xs.length * b`. -/
theorem listSumQ_le_length_mul {xs : List ℚ} {b : ℚ} (h : ∀ x ∈ xs, x ≤ b) :
    listSumQ xs ≤ (xs.length : ℚ) * b := by
  induction xs with
  | nil => simp [listSumQ]
  | cons a tl ih =>
      simp only [listSumQ, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha : a ≤ b := h a (List.mem_cons_self ..)
      have htl : listSumQ tl ≤ (tl.length : ℚ) * b :=
        ih (fun y hy => h y (List.mem_cons_of_mem a hy))
      linarith

/-- If every element of `xs` is in `[0, 1]`, then `0 ≤ listAvgQ xs ≤ 1`. -/
theorem listAvgQ_bounds {xs : List ℚ} (h0 : ∀ x ∈ xs, (0 : ℚ) ≤ x) (h1 : ∀ x ∈ xs, x ≤ 1) :
    0 ≤ listAvgQ xs ∧ listAvgQ xs ≤ 1 := by
  unfold listAvgQ
  split_ifs with hlen
  · exact ⟨le_refl 0, by norm_num⟩
  · have hpos : (0 : ℚ) < (xs.length : ℚ) := by
      have : 0 < xs.length := Nat.pos_of_ne_zero hlen
      exact Nat.cast_pos.mpr this
    refine ⟨div_nonneg (listSumQ_nonneg h0) (le_of_lt hpos), ?_⟩
    rw [div_le_one hpos]
    simpa using listSumQ_le_length_mul h1

/-- Pointwise monotonicity of `listSumQ`. -/
theorem listSumQ_mono {xs ys : List ℚ} (hlen : xs.length = ys.length)
    (hle : ∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ ys[i]) :
    listSumQ xs ≤ listSumQ ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact le_refl 0
      | cons _ _ => simp at hlen
  | cons a tl ih =>
      cases ys with
      | nil => simp at hlen
      | cons b tl' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have h0 : a ≤ b := hle 0 (by simp) (by simp)
          have hrest : listSumQ tl ≤ listSumQ tl' :=
            ih hlen (fun i hi1 hi2 => hle (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2))
          simp only [listSumQ]
          linarith

/-- Pointwise monotonicity of `listMaxQ`. -/
theorem listMaxQ_mono {xs ys : List ℚ} (hlen : xs.length = ys.length)
    (hle : ∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ ys[i]) :
    listMaxQ xs ≤ listMaxQ ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact le_refl 0
      | cons _ _ => simp at hlen
  | cons a tl ih =>
      cases ys with
      | nil => simp at hlen
      | cons b tl' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          cases tl with
          | nil =>
              cases tl' with
              | nil => exact hle 0 (by simp) (by simp)
              | cons _ _ => simp at hlen
          | cons c rest =>
              cases tl' with
              | nil => simp at hlen
              | cons d rest' =>
                  have h0 : a ≤ b := hle 0 (by simp) (by simp)
                  have hrest : listMaxQ (c :: rest) ≤ listMaxQ (d :: rest') :=
                    ih hlen (fun i hi1 hi2 => hle (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2))
                  simp only [listMaxQ]
                  exact max_le_max h0 hrest

/-- Pointwise monotonicity of `listAvgQ`. -/
theorem listAvgQ_mono {xs ys : List ℚ} (hlen : xs.length = ys.length)
    (hle : ∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ ys[i]) :
    listAvgQ xs ≤ listAvgQ ys := by
  unfold listAvgQ
  rw [hlen]
  split_ifs with h0
  · exact le_refl 0
  · have hpos : (0 : ℚ) ≤ (ys.length : ℚ) := Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right (listSumQ_mono hlen hle) hpos

/-! ## Section 2: Finite-Horizon Games Against Nature (`StochasticGame`) -/

/-- Node modes in a finite-horizon Game Against Nature: existential player (`exist`),
uniform chance player (`nature`), terminal win (`win`), and terminal loss (`lose`). -/
inductive GMode where
  -- Existential player chooses a move to maximize winning probability.
  | exist
  -- Nature moves uniformly at random among the available successors.
  | nature
  -- Terminal winning configuration (winning probability `1`).
  | win
  -- Terminal losing configuration (winning probability `0`).
  | lose
  deriving DecidableEq, Repr

/-- A finite-horizon Game Against Nature on configuration type `C`: each configuration has
a `GMode` and a finite list of successor configurations. -/
structure StochasticGame (C : Type) where
  -- Role of each configuration.
  mode : C → GMode
  -- Finite list of successor configurations.
  next : C → List C

namespace StochasticGame

variable {C : Type}

/-- Exact rational Bellman optimal winning probability of `G` from configuration `c`
within horizon `t`. At horizon `0`, only `.win` configurations win. -/
def val (G : StochasticGame C) : ℕ → C → ℚ
  | 0, c => if G.mode c = .win then 1 else 0
  | t + 1, c =>
      match G.mode c with
      | .win => 1
      | .lose => 0
      | .exist => listMaxQ ((G.next c).map (G.val t))
      | .nature => listAvgQ ((G.next c).map (G.val t))

/-- Exact winning probability lies in `[0, 1]` at every horizon and configuration. -/
theorem val_bounds (G : StochasticGame C) : ∀ (t : ℕ) (c : C), 0 ≤ G.val t c ∧ G.val t c ≤ 1
  | 0, c => by
      simp only [val]
      split_ifs <;> constructor <;> norm_num
  | t + 1, c => by
      simp only [val]
      cases G.mode c with
      | win => exact ⟨by norm_num, le_refl 1⟩
      | lose => exact ⟨le_refl 0, by norm_num⟩
      | exist =>
          refine ⟨listMaxQ_nonneg (fun x hx => ?_), listMaxQ_le (by norm_num) (fun x hx => ?_)⟩
          · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
            exact (val_bounds G t d).1
          · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
            exact (val_bounds G t d).2
      | nature =>
          exact listAvgQ_bounds
            (fun x hx => by
              obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
              exact (val_bounds G t d).1)
            (fun x hx => by
              obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
              exact (val_bounds G t d).2)

/-- Bellman equation at a binary existential node. -/
theorem val_succ_exist_two {G : StochasticGame C} {c d₀ d₁ : C} (t : ℕ)
    (hm : G.mode c = .exist) (hn : G.next c = [d₀, d₁]) :
    G.val (t + 1) c = max (G.val t d₀) (G.val t d₁) := by
  simp [val, hm, hn]

/-- Bellman equation at a binary Nature (uniform random) node. -/
theorem val_succ_nature_two {G : StochasticGame C} {c d₀ d₁ : C} (t : ℕ)
    (hm : G.mode c = .nature) (hn : G.next c = [d₀, d₁]) :
    G.val (t + 1) c = (G.val t d₀ + G.val t d₁) / 2 := by
  simp [val, hm, hn]

/-- A finite-horizon deterministic strategy for the existential player: given remaining
horizon `t` and configuration `c`, selects a successor index in `G.next c`. -/
abbrev Strategy (C : Type) := ℕ → C → ℕ

/-- Exact winning probability achieved by a fixed existential strategy `σ` against uniform
Nature within horizon `t`. An out-of-range move index at an existential node forfeits (`0`). -/
def evalStrategy (G : StochasticGame C) (σ : Strategy C) : ℕ → C → ℚ
  | 0, c => if G.mode c = .win then 1 else 0
  | t + 1, c =>
      match G.mode c with
      | .win => 1
      | .lose => 0
      | .exist =>
          let xs := G.next c
          match xs[σ (t + 1) c]? with
          | some d => G.evalStrategy σ t d
          | none => 0
      | .nature => listAvgQ ((G.next c).map (G.evalStrategy σ t))

/-- Every strategy achieves winning probability at most `G.val t c`. -/
theorem evalStrategy_le_val (G : StochasticGame C) (σ : Strategy C) :
    ∀ (t : ℕ) (c : C), G.evalStrategy σ t c ≤ G.val t c
  | 0, c => le_refl _
  | t + 1, c => by
      simp only [evalStrategy, val]
      cases G.mode c with
      | win => exact le_refl 1
      | lose => exact le_refl 0
      | exist =>
          dsimp only
          set xs := G.next c
          rcases hget : xs[σ (t + 1) c]? with _ | d
          · exact listMaxQ_nonneg (fun x hx => by
              obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
              exact (val_bounds G t e).1)
          · have hmem : d ∈ xs := List.mem_of_getElem? hget
            have hvalmem : G.val t d ∈ xs.map (G.val t) := List.mem_map_of_mem hmem
            exact le_trans (evalStrategy_le_val G σ t d) (le_listMaxQ_of_mem hvalmem)
      | nature =>
          refine listAvgQ_mono (by simp) (fun i hx hy => ?_)
          simp only [List.length_map] at hx
          simp only [List.getElem_map]
          set xs := G.next c
          exact evalStrategy_le_val G σ t (xs[i]'hx)

/-- Constructive Bellman-optimal strategy choosing the argmax successor at every existential node. -/
def optStrategy (G : StochasticGame C) : Strategy C
  | 0, _ => 0
  | t + 1, c => listArgMaxQ ((G.next c).map (G.val t))

/-- The constructive optimal strategy `G.optStrategy` attains `G.val t c` exactly. -/
theorem evalStrategy_optStrategy (G : StochasticGame C) :
    ∀ (t : ℕ) (c : C), G.evalStrategy G.optStrategy t c = G.val t c
  | 0, c => rfl
  | t + 1, c => by
      simp only [evalStrategy, val]
      cases G.mode c with
      | win => rfl
      | lose => rfl
      | exist =>
          dsimp only
          cases hnext : G.next c with
          | nil => simp [optStrategy, listMaxQ]
          | cons d ds =>
              set xs : List C := d :: ds
              have hne : xs.map (G.val t) ≠ [] := by simp [xs]
              have hidx : listArgMaxQ (xs.map (G.val t)) < xs.length := by
                have := listArgMaxQ_lt hne
                simpa using this
              have hgetMap := getElem?_listArgMaxQ hne
              have hget : xs[listArgMaxQ (xs.map (G.val t))]? =
                  some (xs[listArgMaxQ (xs.map (G.val t))]'hidx) :=
                List.getElem?_eq_getElem hidx
              simp only [optStrategy, hnext]
              change (match xs[listArgMaxQ (xs.map (G.val t))]? with
                | some e => G.evalStrategy G.optStrategy t e
                | none => 0) = listMaxQ (xs.map (G.val t))
              rw [hget]
              dsimp only
              rw [evalStrategy_optStrategy G t]
              have heq : some (G.val t (xs[listArgMaxQ (xs.map (G.val t))]'hidx)) =
                  some (listMaxQ (xs.map (G.val t))) := by
                rw [← hgetMap, List.getElem?_map, hget]
                rfl
              exact Option.some.inj heq
      | nature =>
          have hmap : (G.next c).map (G.evalStrategy G.optStrategy t) =
              (G.next c).map (G.val t) :=
            List.map_congr_left (fun d _ => evalStrategy_optStrategy G t d)
          rw [hmap]

/-- Bellman optimality characterization: `G.val t c` is both an upper bound on all strategies
and attained by an explicit strategy. -/
theorem val_eq_max_strategy (G : StochasticGame C) (t : ℕ) (c : C) :
    (∀ σ : Strategy C, G.evalStrategy σ t c ≤ G.val t c) ∧
      ∃ σ : Strategy C, G.evalStrategy σ t c = G.val t c :=
  ⟨fun σ => G.evalStrategy_le_val σ t c, ⟨G.optStrategy, G.evalStrategy_optStrategy t c⟩⟩

end StochasticGame

/-! ## Section 3: General Weighted Finite-Fanout Games Against Nature (`WeightedGame`) -/

/-- Exact rational weighted expectation over a finite list of `(outcome, probability)` pairs. -/
def weightedSumQ {C : Type} (f : C → ℚ) : List (C × ℚ) → ℚ
  | [] => 0
  | (c, p) :: rest => p * f c + weightedSumQ f rest

/-- Validity of a finite rational probability distribution: all weights are nonnegative and sum to `1`. -/
def ValidDist {C : Type} (dist : List (C × ℚ)) : Prop :=
  (∀ pair ∈ dist, (0 : ℚ) ≤ pair.2) ∧ listSumQ (dist.map Prod.snd) = 1

/-- If `f c ∈ [0, 1]` everywhere and `dist` is a valid probability distribution, then
`weightedSumQ f dist ∈ [0, 1]`. -/
theorem weightedSumQ_bounds {C : Type} {f : C → ℚ} {dist : List (C × ℚ)}
    (hf : ∀ c, 0 ≤ f c ∧ f c ≤ 1) (hd : ValidDist dist) :
    0 ≤ weightedSumQ f dist ∧ weightedSumQ f dist ≤ 1 := by
  have haux : ∀ (l : List (C × ℚ)), (∀ pair ∈ l, (0 : ℚ) ≤ pair.2) →
      0 ≤ weightedSumQ f l ∧ weightedSumQ f l ≤ listSumQ (l.map Prod.snd) := by
    intro l hl
    induction l with
    | nil => exact ⟨le_refl 0, le_refl 0⟩
    | cons pair tl ih =>
        obtain ⟨c, p⟩ := pair
        have hp : 0 ≤ p := hl (c, p) (List.mem_cons_self ..)
        obtain ⟨h0, h1⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        obtain ⟨hf0, hf1⟩ := hf c
        simp only [weightedSumQ, List.map_cons, listSumQ]
        refine ⟨add_nonneg (mul_nonneg hp hf0) h0, ?_⟩
        have hpmul : p * f c ≤ p * 1 := mul_le_mul_of_nonneg_left hf1 hp
        linarith
  obtain ⟨h0, h1⟩ := haux dist hd.1
  rw [hd.2] at h1
  exact ⟨h0, h1⟩

/-- Pointwise monotonicity of `weightedSumQ` for nonnegative weights. -/
theorem weightedSumQ_mono {C : Type} {f g : C → ℚ} {dist : List (C × ℚ)}
    (hp : ∀ pair ∈ dist, (0 : ℚ) ≤ pair.2) (hfg : ∀ c, f c ≤ g c) :
    weightedSumQ f dist ≤ weightedSumQ g dist := by
  induction dist with
  | nil => exact le_refl 0
  | cons pair tl ih =>
      obtain ⟨c, p⟩ := pair
      have hp0 : 0 ≤ p := hp (c, p) (List.mem_cons_self ..)
      have htl := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      have hmul : p * f c ≤ p * g c := mul_le_mul_of_nonneg_left (hfg c) hp0
      simp only [weightedSumQ]
      linarith

/-- A weighted finite-fanout Game Against Nature with arbitrary rational transition
distributions at `nature` nodes. -/
structure WeightedGame (C : Type) where
  -- Role of each configuration.
  mode : C → GMode
  -- Existential successor list.
  next : C → List C
  -- Rational probability distribution over successors at Nature nodes.
  dist : C → List (C × ℚ)

namespace WeightedGame

variable {C : Type}

/-- Exact rational Bellman value function of a `WeightedGame`. -/
def val (W : WeightedGame C) : ℕ → C → ℚ
  | 0, c => if W.mode c = .win then 1 else 0
  | t + 1, c =>
      match W.mode c with
      | .win => 1
      | .lose => 0
      | .exist => listMaxQ ((W.next c).map (W.val t))
      | .nature => weightedSumQ (W.val t) (W.dist c)

/-- Every valid `WeightedGame` has Bellman values in `[0, 1]`. -/
theorem val_bounds (W : WeightedGame C) (hvalid : ∀ c, W.mode c = .nature → ValidDist (W.dist c)) :
    ∀ (t : ℕ) (c : C), 0 ≤ W.val t c ∧ W.val t c ≤ 1
  | 0, c => by
      simp only [val]
      split_ifs <;> constructor <;> norm_num
  | t + 1, c => by
      simp only [val]
      cases hm : W.mode c with
      | win => exact ⟨by norm_num, le_refl 1⟩
      | lose => exact ⟨le_refl 0, by norm_num⟩
      | exist =>
          refine ⟨listMaxQ_nonneg (fun x hx => ?_), listMaxQ_le (by norm_num) (fun x hx => ?_)⟩
          · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
            exact (val_bounds W hvalid t d).1
          · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
            exact (val_bounds W hvalid t d).2
      | nature =>
          exact weightedSumQ_bounds (val_bounds W hvalid t) (hvalid c hm)

/-- Uniform distribution over a list `xs` of length `k`, assigning weight `1 / k` to each entry. -/
def uniformDist (xs : List C) : List (C × ℚ) :=
  xs.map fun c => (c, (1 : ℚ) / (xs.length : ℚ))

/-- Helper: `weightedSumQ` against constant weight `w` equals `w * listSumQ (xs.map f)`. -/
theorem weightedSumQ_const_weight (f : C → ℚ) (w : ℚ) (xs : List C) :
    weightedSumQ f (xs.map fun c => (c, w)) = w * listSumQ (xs.map f) := by
  induction xs with
  | nil => simp [weightedSumQ, listSumQ]
  | cons x tl ih =>
      simp only [List.map_cons, weightedSumQ, listSumQ, ih]
      ring

/-- Every uniform `StochasticGame` embeds into `WeightedGame` with identical values. -/
def ofUniform (G : StochasticGame C) : WeightedGame C where
  mode := G.mode
  next := G.next
  dist c := uniformDist (G.next c)

/-- The weighted embedding preserves the Bellman value function identically at all horizons. -/
theorem val_ofUniform (G : StochasticGame C) :
    ∀ (t : ℕ) (c : C), (ofUniform G).val t c = G.val t c
  | 0, _ => rfl
  | t + 1, c => by
      simp only [val, StochasticGame.val]
      change (match G.mode c with
        | .win => 1
        | .lose => 0
        | .exist => listMaxQ ((G.next c).map ((ofUniform G).val t))
        | .nature => weightedSumQ ((ofUniform G).val t) (uniformDist (G.next c))) = _
      cases G.mode c with
      | win => rfl
      | lose => rfl
      | exist =>
          have hmap : (G.next c).map ((ofUniform G).val t) = (G.next c).map (G.val t) :=
            List.map_congr_left (fun d _ => val_ofUniform G t d)
          rw [hmap]
      | nature =>
          have hmap : (G.next c).map ((ofUniform G).val t) = (G.next c).map (G.val t) :=
            List.map_congr_left (fun d _ => val_ofUniform G t d)
          unfold uniformDist listAvgQ
          rw [weightedSumQ_const_weight, hmap]
          split_ifs with hlen
          · have hnil : G.next c = [] := by
              have : (G.next c).length = 0 := by simpa using hlen
              exact List.eq_nil_of_length_eq_zero this
            simp [hnil, listSumQ]
          · simp only [List.length_map]
            ring

end WeightedGame

/-! ## Section 4: Concrete Stochastic Satisfiability (`SSAT`) and Exact Dyadic Scaling -/

/-- Quantifiers in a Stochastic Satisfiability (`SSAT`) prefix: existential (`∃`) or uniform
random (`R`, setting the variable to `false`/`true` with probability `1/2` each). -/
inductive SQuant where
  -- Existential quantifier (`∃`): maximizes winning probability over `{false, true}`.
  | exist
  -- Uniform random quantifier (`R`): averages winning probability over `{false, true}`.
  | rand
  deriving DecidableEq, Repr

/-- Number of random (`R`) quantifiers in an `SSAT` quantifier prefix. -/
def randCount : List SQuant → ℕ
  | [] => 0
  | .exist :: qs => randCount qs
  | .rand :: qs => randCount qs + 1

/-- `randCount` is additive under prefix concatenation. -/
@[simp] theorem randCount_append (qs₁ qs₂ : List SQuant) :
    randCount (qs₁ ++ qs₂) = randCount qs₁ + randCount qs₂ := by
  induction qs₁ with
  | nil => simp [randCount]
  | cons q tl ih =>
      cases q
      · simp [randCount, ih]
      · simp [randCount, ih]; omega

/-- `randCount qs` never exceeds `qs.length`. -/
theorem randCount_le_length (qs : List SQuant) : randCount qs ≤ qs.length := by
  induction qs with
  | nil => exact le_refl 0
  | cons q tl ih =>
      cases q <;> simp [randCount] <;> omega

/-- Exact rational optimal winning probability `ssatValue` of a prenex `SSAT` instance
`Q₁ x₁ ⋯ Qₖ xₖ f(x₁, …, xₖ)`. -/
def ssatValue : (qs : List SQuant) → Formula qs.length → ℚ
  | [], f => if f.eval Fin.elim0 then 1 else 0
  | .exist :: qs, f => max (ssatValue qs (f.restrict false)) (ssatValue qs (f.restrict true))
  | .rand :: qs, f => (ssatValue qs (f.restrict false) + ssatValue qs (f.restrict true)) / 2

/-- Exact integer-scaled dyadic numerator `2^{randCount qs} · ssatValue qs f`. -/
def ssatScaledVal : (qs : List SQuant) → Formula qs.length → ℕ
  | [], f => if f.eval Fin.elim0 then 1 else 0
  | .exist :: qs, f => max (ssatScaledVal qs (f.restrict false)) (ssatScaledVal qs (f.restrict true))
  | .rand :: qs, f => ssatScaledVal qs (f.restrict false) + ssatScaledVal qs (f.restrict true)

/-- `ssatScaledVal qs f` is bounded above by `2 ^ (randCount qs)`. -/
theorem ssatScaledVal_le : ∀ (qs : List SQuant) (f : Formula qs.length),
    ssatScaledVal qs f ≤ 2 ^ randCount qs
  | [], f => by
      simp only [ssatScaledVal, randCount, pow_zero]
      split_ifs <;> decide
  | .exist :: qs, f => by
      simp only [ssatScaledVal, randCount]
      exact max_le (ssatScaledVal_le qs _) (ssatScaledVal_le qs _)
  | .rand :: qs, f => by
      simp only [ssatScaledVal, randCount, pow_succ]
      have h0 := ssatScaledVal_le qs (f.restrict false)
      have h1 := ssatScaledVal_le qs (f.restrict true)
      omega

/-- Helper: division by a nonnegative rational distributes over `max`. -/
theorem max_div_eq_div_max {a b c : ℚ} (hc : 0 ≤ c) :
    max (a / c) (b / c) = max a b / c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

/-- Exact dyadic identity: `ssatValue qs f = (ssatScaledVal qs f : ℚ) / 2 ^ (randCount qs)`. -/
theorem ssatValue_eq_scaled : ∀ (qs : List SQuant) (f : Formula qs.length),
    ssatValue qs f = (ssatScaledVal qs f : ℚ) / (2 : ℚ) ^ randCount qs
  | [], f => by
      simp only [ssatValue, ssatScaledVal, randCount, pow_zero, div_one]
      split_ifs <;> norm_num
  | .exist :: qs, f => by
      simp only [ssatValue, ssatScaledVal, randCount]
      rw [ssatValue_eq_scaled qs (f.restrict false), ssatValue_eq_scaled qs (f.restrict true)]
      have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ randCount qs := by positivity
      rw [Nat.cast_max, max_div_eq_div_max hpos]
  | .rand :: qs, f => by
      simp only [ssatValue, ssatScaledVal, randCount]
      rw [ssatValue_eq_scaled qs (f.restrict false), ssatValue_eq_scaled qs (f.restrict true)]
      have hne : ((2 : ℚ) ^ randCount qs) ≠ 0 := by positivity
      push_cast
      rw [pow_succ]
      field_simp [hne]

/-- `ssatValue qs f` always lies in `[0, 1]`. -/
theorem ssatValue_bounds (qs : List SQuant) (f : Formula qs.length) :
    0 ≤ ssatValue qs f ∧ ssatValue qs f ≤ 1 := by
  rw [ssatValue_eq_scaled]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ randCount qs := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), ?_⟩
  rw [div_le_one hpos]
  exact_mod_cast ssatScaledVal_le qs f

/-- Strict `SSAT` decision predicate at rational threshold `θ`: `ssatValue qs f > θ`. -/
def SSAT_gt (θ : ℚ) (qs : List SQuant) (f : Formula qs.length) : Prop :=
  ssatValue qs f > θ

/-- Non-strict `SSAT` decision predicate at rational threshold `θ`: `ssatValue qs f ≥ θ`. -/
def SSAT_ge (θ : ℚ) (qs : List SQuant) (f : Formula qs.length) : Prop :=
  ssatValue qs f ≥ θ

/-- Exact integer characterization of `ssatValue qs f > 1 / 2`. -/
theorem ssatValue_gt_half_iff (qs : List SQuant) (f : Formula qs.length) :
    ssatValue qs f > 1 / 2 ↔ 2 * ssatScaledVal qs f > 2 ^ randCount qs := by
  rw [ssatValue_eq_scaled]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ randCount qs := by positivity
  constructor
  · intro h
    have hmul : (1 / 2 : ℚ) * (2 : ℚ) ^ randCount qs < (ssatScaledVal qs f : ℚ) := by
      rwa [gt_iff_lt, lt_div_iff₀ hpos] at h
    have h2 : (2 : ℚ) ^ randCount qs < 2 * (ssatScaledVal qs f : ℚ) := by linarith
    exact_mod_cast h2
  · intro h
    have h2 : (2 : ℚ) ^ randCount qs < 2 * (ssatScaledVal qs f : ℚ) := by exact_mod_cast h
    have hmul : (1 / 2 : ℚ) * (2 : ℚ) ^ randCount qs < (ssatScaledVal qs f : ℚ) := by linarith
    rwa [gt_iff_lt, lt_div_iff₀ hpos]

/-- Exact integer characterization of `ssatValue qs f ≥ 1 / 2`. -/
theorem ssatValue_ge_half_iff (qs : List SQuant) (f : Formula qs.length) :
    ssatValue qs f ≥ 1 / 2 ↔ 2 * ssatScaledVal qs f ≥ 2 ^ randCount qs := by
  rw [ssatValue_eq_scaled]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ randCount qs := by positivity
  constructor
  · intro h
    have hmul : (1 / 2 : ℚ) * (2 : ℚ) ^ randCount qs ≤ (ssatScaledVal qs f : ℚ) := by
      rwa [ge_iff_le, le_div_iff₀ hpos] at h
    have h2 : (2 : ℚ) ^ randCount qs ≤ 2 * (ssatScaledVal qs f : ℚ) := by linarith
    exact_mod_cast h2
  · intro h
    have h2 : (2 : ℚ) ^ randCount qs ≤ 2 * (ssatScaledVal qs f : ℚ) := by exact_mod_cast h
    have hmul : (1 / 2 : ℚ) * (2 : ℚ) ^ randCount qs ≤ (ssatScaledVal qs f : ℚ) := by linarith
    rwa [ge_iff_le, le_div_iff₀ hpos]

/-- Exact integer characterization of `ssatValue qs f = 1`. -/
theorem ssatValue_eq_one_iff (qs : List SQuant) (f : Formula qs.length) :
    ssatValue qs f = 1 ↔ ssatScaledVal qs f = 2 ^ randCount qs := by
  rw [ssatValue_eq_scaled]
  have hne : ((2 : ℚ) ^ randCount qs) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hne]
  exact_mod_cast Iff.rfl

/-- Exact integer characterization of `ssatValue qs f > 0`. -/
theorem ssatValue_pos_iff (qs : List SQuant) (f : Formula qs.length) :
    ssatValue qs f > 0 ↔ 0 < ssatScaledVal qs f := by
  rw [ssatValue_eq_scaled]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ randCount qs := by positivity
  rw [gt_iff_lt, div_pos_iff_of_pos_right hpos]
  exact_mod_cast Iff.rfl

/-- Exact integer cross-multiplication for general rational threshold `a / b` (`0 < b`). -/
theorem ssatValue_gt_rat_iff (qs : List SQuant) (f : Formula qs.length)
    (a b : ℕ) (hb : 0 < b) :
    ssatValue qs f > (a : ℚ) / (b : ℚ) ↔ b * ssatScaledVal qs f > a * 2 ^ randCount qs := by
  rw [ssatValue_eq_scaled]
  have hpos1 : (0 : ℚ) < (2 : ℚ) ^ randCount qs := by positivity
  have hpos2 : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  rw [gt_iff_lt, div_lt_div_iff₀ hpos2 hpos1]
  have hcast : ((a * 2 ^ randCount qs : ℕ) : ℚ) < ((b * ssatScaledVal qs f : ℕ) : ℚ) ↔
      a * 2 ^ randCount qs < b * ssatScaledVal qs f := Nat.cast_lt
  constructor
  · intro h
    apply hcast.mp
    push_cast
    linarith
  · intro h
    have h' := hcast.mpr h
    push_cast at h'
    linarith

/-- Threshold monotonicity: lowering the threshold preserves `SSAT_gt`. -/
theorem ssat_gt_mono {θ₁ θ₂ : ℚ} (h : θ₁ ≤ θ₂) {qs : List SQuant} {f : Formula qs.length}
    (hs : SSAT_gt θ₂ qs f) : SSAT_gt θ₁ qs f :=
  lt_of_le_of_lt h hs

/-- Embedding `SSAT` as a concrete finite-horizon `StochasticGame`. -/
def ssatGame : StochasticGame ((qs : List SQuant) × Formula qs.length) where
  mode
    | ⟨[], f⟩ => if f.eval Fin.elim0 then .win else .lose
    | ⟨.exist :: _, _⟩ => .exist
    | ⟨.rand :: _, _⟩ => .nature
  next
    | ⟨[], _⟩ => []
    | ⟨_ :: qs, f⟩ => [⟨qs, f.restrict false⟩, ⟨qs, f.restrict true⟩]

/-- The Game Against Nature `ssatGame` computes `ssatValue` identically at horizon `qs.length`. -/
theorem ssatGame_val_eq_ssatValue : ∀ (qs : List SQuant) (f : Formula qs.length),
    ssatGame.val qs.length ⟨qs, f⟩ = ssatValue qs f
  | [], f => by
      simp only [List.length_nil, StochasticGame.val, ssatGame, ssatValue]
      by_cases h : f.eval Fin.elim0 = true <;> simp [h]
  | .exist :: qs, f => by
      simp only [List.length_cons, ssatValue]
      rw [StochasticGame.val_succ_exist_two qs.length rfl rfl]
      rw [ssatGame_val_eq_ssatValue qs (f.restrict false),
        ssatGame_val_eq_ssatValue qs (f.restrict true)]
  | .rand :: qs, f => by
      simp only [List.length_cons, ssatValue]
      rw [StochasticGame.val_succ_nature_two qs.length rfl rfl]
      rw [ssatGame_val_eq_ssatValue qs (f.restrict false),
        ssatGame_val_eq_ssatValue qs (f.restrict true)]

/-- `ssatValue` is the exact maximum winning probability over all `ssatGame` strategies. -/
theorem ssatValue_eq_max_strategy (qs : List SQuant) (f : Formula qs.length) :
    (∀ σ : StochasticGame.Strategy ((qs : List SQuant) × Formula qs.length),
      ssatGame.evalStrategy σ qs.length ⟨qs, f⟩ ≤ ssatValue qs f) ∧
    ∃ σ : StochasticGame.Strategy ((qs : List SQuant) × Formula qs.length),
      ssatGame.evalStrategy σ qs.length ⟨qs, f⟩ = ssatValue qs f := by
  rw [← ssatGame_val_eq_ssatValue qs f]
  exact ssatGame.val_eq_max_strategy qs.length ⟨qs, f⟩

/-! ## Section 5: Rational-Weighted `SSAT` (`WSQuant`) and Probability-Shift Lipschitz Bound -/

/-- Weighted `SSAT` quantifiers: existential (`∃`) or rational-bias chance node (`rand p`),
setting the variable to `true` with probability `p` and `false` with probability `1 - p`. -/
inductive WSQuant where
  -- Existential quantifier (`∃`).
  | exist
  -- Biased random quantifier setting the variable to `true` with probability `p`.
  | rand (p : ℚ)
  deriving DecidableEq, Repr

/-- Every chance weight in a `WSQuant` prefix lies in `[0, 1]`. -/
def ValidWSQuant : List WSQuant → Prop
  | [] => True
  | .exist :: qs => ValidWSQuant qs
  | .rand p :: qs => (0 ≤ p ∧ p ≤ 1) ∧ ValidWSQuant qs

/-- Exact rational Bellman winning probability of a weighted `SSAT` formula. -/
def wssatValue : (qs : List WSQuant) → Formula qs.length → ℚ
  | [], f => if f.eval Fin.elim0 then 1 else 0
  | .exist :: qs, f => max (wssatValue qs (f.restrict false)) (wssatValue qs (f.restrict true))
  | .rand p :: qs, f =>
      (1 - p) * wssatValue qs (f.restrict false) + p * wssatValue qs (f.restrict true)

/-- Embedding uniform `SQuant` into `WSQuant` with weight `1 / 2`. -/
def toWSQuant : List SQuant → List WSQuant
  | [] => []
  | .exist :: qs => .exist :: toWSQuant qs
  | .rand :: qs => .rand (1 / 2) :: toWSQuant qs

/-- Length preservation of `toWSQuant`. -/
@[simp] theorem toWSQuant_length (qs : List SQuant) : (toWSQuant qs).length = qs.length := by
  induction qs with
  | nil => rfl
  | cons q tl ih => cases q <;> simp [toWSQuant, ih]

/-- `toWSQuant qs` always has valid weights in `[0, 1]`. -/
theorem validWSQuant_toWSQuant (qs : List SQuant) : ValidWSQuant (toWSQuant qs) := by
  induction qs with
  | nil => trivial
  | cons q tl ih =>
      cases q with
      | exist => exact ih
      | rand => exact ⟨⟨by norm_num, by norm_num⟩, ih⟩

/-- Helper: casting a `Formula` across an arity equality commutes with `restrict`. -/
theorem formula_cast_restrict {n m : ℕ} (h : n = m) (f : Formula (n + 1)) (b : Bool) :
    (cast (congrArg (fun k => Formula (k + 1)) h) f).restrict b =
      cast (congrArg Formula h) (f.restrict b) := by
  cases h
  rfl

/-- Uniform `ssatValue` agrees with `wssatValue` at weight `1 / 2`. -/
theorem wssatValue_toWSQuant : ∀ (qs : List SQuant) (f : Formula qs.length),
    wssatValue (toWSQuant qs) (cast (congrArg Formula (toWSQuant_length qs).symm) f) = ssatValue qs f
  | [], f => rfl
  | .exist :: qs, f => by
      simp only [toWSQuant, wssatValue, ssatValue]
      rw [formula_cast_restrict (toWSQuant_length qs).symm f false,
        formula_cast_restrict (toWSQuant_length qs).symm f true,
        wssatValue_toWSQuant qs _, wssatValue_toWSQuant qs _]
  | .rand :: qs, f => by
      simp only [toWSQuant, wssatValue, ssatValue]
      rw [formula_cast_restrict (toWSQuant_length qs).symm f false,
        formula_cast_restrict (toWSQuant_length qs).symm f true,
        wssatValue_toWSQuant qs _, wssatValue_toWSQuant qs _]
      ring

/-- Every valid weighted `SSAT` formula has value in `[0, 1]`. -/
theorem wssatValue_bounds : ∀ (qs : List WSQuant) (f : Formula qs.length),
    ValidWSQuant qs → 0 ≤ wssatValue qs f ∧ wssatValue qs f ≤ 1
  | [], f, _ => by
      simp only [wssatValue]
      split_ifs <;> constructor <;> norm_num
  | .exist :: qs, f, hv => by
      obtain ⟨h0l, h1l⟩ := wssatValue_bounds qs (f.restrict false) hv
      obtain ⟨h0r, h1r⟩ := wssatValue_bounds qs (f.restrict true) hv
      exact ⟨le_trans h0l (le_max_left _ _), max_le h1l h1r⟩
  | .rand p :: qs, f, ⟨⟨hp0, hp1⟩, hv⟩ => by
      obtain ⟨h0l, h1l⟩ := wssatValue_bounds qs (f.restrict false) hv
      obtain ⟨h0r, h1r⟩ := wssatValue_bounds qs (f.restrict true) hv
      simp only [wssatValue]
      constructor
      · exact add_nonneg (mul_nonneg (by linarith) h0l) (mul_nonneg hp0 h0r)
      · have h1 : (1 - p) * wssatValue qs (f.restrict false) ≤ (1 - p) * 1 :=
          mul_le_mul_of_nonneg_left h1l (by linarith)
        have h2 : p * wssatValue qs (f.restrict true) ≤ p * 1 :=
          mul_le_mul_of_nonneg_left h1r hp0
        linarith

/-- Monotonicity under a single chance-weight increase when the `true` branch dominates
the `false` branch. -/
theorem wssatValue_mono_head_weight {p q : ℚ} (hpq : p ≤ q) (qs : List WSQuant)
    (f : Formula (qs.length + 1))
    (hdom : wssatValue qs (f.restrict false) ≤ wssatValue qs (f.restrict true)) :
    wssatValue (.rand p :: qs) f ≤ wssatValue (.rand q :: qs) f := by
  simp only [wssatValue]
  have hdiff : 0 ≤ (q - p) * (wssatValue qs (f.restrict true) - wssatValue qs (f.restrict false)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Perturbing a single chance quantifier's weight from `p` to `q` shifts `wssatValue` by
at most `|q - p|` (1-Lipschitz sensitivity in each chance bias). -/
theorem wssatValue_lipschitz_head_weight (p q : ℚ) (qs : List WSQuant)
    (f : Formula (qs.length + 1)) (hv : ValidWSQuant qs) :
    |wssatValue (.rand p :: qs) f - wssatValue (.rand q :: qs) f| ≤ |p - q| := by
  obtain ⟨h0l, h1l⟩ := wssatValue_bounds qs (f.restrict false) hv
  obtain ⟨h0r, h1r⟩ := wssatValue_bounds qs (f.restrict true) hv
  have heq : wssatValue (.rand p :: qs) f - wssatValue (.rand q :: qs) f =
      (p - q) * (wssatValue qs (f.restrict true) - wssatValue qs (f.restrict false)) := by
    simp only [wssatValue]; ring
  rw [heq, abs_mul]
  have habs : |wssatValue qs (f.restrict true) - wssatValue qs (f.restrict false)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc |p - q| * |wssatValue qs (f.restrict true) - wssatValue qs (f.restrict false)|
      ≤ |p - q| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = |p - q| := mul_one _

/-! ## Section 6: Exact `QBF` to `SSAT` Embedding (`= 1` and Strict Gap `1 - 2^{-r}`) -/

/-- Translates a prenex `QBF` quantifier prefix (`true` = `∃`, `false` = `∀`) into an `SSAT`
prefix by replacing every universal quantifier `∀` with a uniform random quantifier `R`. -/
def qbfQuantToSQuant : List Bool → List SQuant
  | [] => []
  | true :: qs => .exist :: qbfQuantToSQuant qs
  | false :: qs => .rand :: qbfQuantToSQuant qs

/-- `qbfQuantToSQuant` preserves prefix length. -/
@[simp] theorem qbfQuantToSQuant_length (qs : List Bool) :
    (qbfQuantToSQuant qs).length = qs.length := by
  induction qs with
  | nil => rfl
  | cons q tl ih => cases q <;> simp [qbfQuantToSQuant, ih]

/-- Helper transferring a formula across `qbfQuantToSQuant_length`. -/
def castQBFFormula (qs : List Bool) (f : Formula qs.length) :
    Formula (qbfQuantToSQuant qs).length :=
  cast (congrArg Formula (qbfQuantToSQuant_length qs).symm) f

/-- `castQBFFormula` is the identity on empty prefixes. -/
@[simp] theorem castQBFFormula_nil (f : Formula ([] : List Bool).length) :
    castQBFFormula [] f = f := rfl

/-- `castQBFFormula` commutes with single-variable restriction at an existential head. -/
theorem castQBFFormula_restrict_true (qs : List Bool)
    (f : Formula (true :: qs).length) (b : Bool) :
    (castQBFFormula (true :: qs) f).restrict b =
      castQBFFormula qs (f.restrict b) :=
  formula_cast_restrict (qbfQuantToSQuant_length qs).symm f b

/-- `castQBFFormula` commutes with single-variable restriction at a universal head. -/
theorem castQBFFormula_restrict_false (qs : List Bool)
    (f : Formula (false :: qs).length) (b : Bool) :
    (castQBFFormula (false :: qs) f).restrict b =
      castQBFFormula qs (f.restrict b) :=
  formula_cast_restrict (qbfQuantToSQuant_length qs).symm f b

/-- **Exact Certainty Equivalence (`QBF ↔ SSAT_{= 1}`):** Replacing every `∀` by `R` makes a
prenex `QBF` true if and only if the resulting `SSAT` game achieves scaled value `2 ^ r`. -/
theorem evalQBF_iff_ssatScaledVal_eq_pow : ∀ (qs : List Bool) (f : Formula qs.length),
    evalQBF qs f = true ↔
      ssatScaledVal (qbfQuantToSQuant qs) (castQBFFormula qs f) =
        2 ^ randCount (qbfQuantToSQuant qs)
  | [], f => by
      simp only [evalQBF, qbfQuantToSQuant, castQBFFormula_nil, ssatScaledVal, randCount, pow_zero]
      cases f.eval Fin.elim0 <;> simp
  | true :: qs, f => by
      simp only [evalQBF, qbfQuantToSQuant, ssatScaledVal, randCount, Bool.or_eq_true]
      rw [castQBFFormula_restrict_true qs f false, castQBFFormula_restrict_true qs f true]
      have h0 := evalQBF_iff_ssatScaledVal_eq_pow qs (f.restrict false)
      have h1 := evalQBF_iff_ssatScaledVal_eq_pow qs (f.restrict true)
      have hb0 := ssatScaledVal_le (qbfQuantToSQuant qs) (castQBFFormula qs (f.restrict false))
      have hb1 := ssatScaledVal_le (qbfQuantToSQuant qs) (castQBFFormula qs (f.restrict true))
      rw [h0, h1]
      omega
  | false :: qs, f => by
      simp only [evalQBF, qbfQuantToSQuant, ssatScaledVal, randCount, Bool.and_eq_true, pow_succ]
      rw [castQBFFormula_restrict_false qs f false, castQBFFormula_restrict_false qs f true]
      have h0 := evalQBF_iff_ssatScaledVal_eq_pow qs (f.restrict false)
      have h1 := evalQBF_iff_ssatScaledVal_eq_pow qs (f.restrict true)
      have hb0 := ssatScaledVal_le (qbfQuantToSQuant qs) (castQBFFormula qs (f.restrict false))
      have hb1 := ssatScaledVal_le (qbfQuantToSQuant qs) (castQBFFormula qs (f.restrict true))
      rw [h0, h1]
      omega

/-- **Exact Rational Certainty Equivalence (`QBF ↔ SSAT_{= 1}`):** A prenex `QBF` is true
if and only if its `∀ ↦ R` translation has winning probability exactly `1`. -/
theorem evalQBF_iff_ssatValue_eq_one (qs : List Bool) (f : Formula qs.length) :
    evalQBF qs f = true ↔ ssatValue (qbfQuantToSQuant qs) (castQBFFormula qs f) = 1 := by
  rw [evalQBF_iff_ssatScaledVal_eq_pow, ssatValue_eq_one_iff]

/-- **Falsification Gap Lemma:** Whenever a prenex `QBF` is false, its `∀ ↦ R` translation
loses at least one branch of weight `2^{-r}`, so `ssatScaledVal ≤ 2 ^ r - 1`. -/
theorem ssatScaledVal_le_sub_one_of_evalQBF_false (qs : List Bool) (f : Formula qs.length)
    (hf : evalQBF qs f = false) :
    ssatScaledVal (qbfQuantToSQuant qs) (castQBFFormula qs f) + 1 ≤
      2 ^ randCount (qbfQuantToSQuant qs) := by
  have hle := ssatScaledVal_le (qbfQuantToSQuant qs) (castQBFFormula qs f)
  have hne : ssatScaledVal (qbfQuantToSQuant qs) (castQBFFormula qs f) ≠
      2 ^ randCount (qbfQuantToSQuant qs) := by
    intro heq
    have ht := (evalQBF_iff_ssatScaledVal_eq_pow qs f).mpr heq
    rw [hf] at ht
    cases ht
  omega

/-- **Rational Strict Gap (`QBF ↔ SSAT_{> 1 - 2^{-r}}`):** A prenex `QBF` with `r` universal
quantifiers is true if and only if its `∀ ↦ R` translation has winning probability strictly
greater than `1 - 1 / 2 ^ r`. -/
theorem evalQBF_iff_ssatValue_gt_one_sub_inv_pow (qs : List Bool) (f : Formula qs.length) :
    evalQBF qs f = true ↔
      ssatValue (qbfQuantToSQuant qs) (castQBFFormula qs f) >
        1 - (1 : ℚ) / (2 : ℚ) ^ randCount (qbfQuantToSQuant qs) := by
  set r := randCount (qbfQuantToSQuant qs)
  have hpos : (0 : ℚ) < (2 : ℚ) ^ r := by positivity
  constructor
  · intro ht
    rw [(evalQBF_iff_ssatValue_eq_one qs f).mp ht]
    have hinv : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ r := div_pos one_pos hpos
    linarith
  · intro hgt
    by_contra hnt
    have hf : evalQBF qs f = false := Bool.eq_false_iff.mpr hnt
    have hgap := ssatScaledVal_le_sub_one_of_evalQBF_false qs f hf
    rw [ssatValue_eq_scaled] at hgt
    have hcast : ((ssatScaledVal (qbfQuantToSQuant qs) (castQBFFormula qs f) : ℚ) + 1) ≤
        (2 : ℚ) ^ r := by exact_mod_cast hgap
    have hle : (ssatScaledVal (qbfQuantToSQuant qs) (castQBFFormula qs f) : ℚ) / (2 : ℚ) ^ r ≤
        1 - (1 : ℚ) / (2 : ℚ) ^ r := by
      have hsub : (ssatScaledVal (qbfQuantToSQuant qs) (castQBFFormula qs f) : ℚ) ≤
          (2 : ℚ) ^ r - 1 := by linarith
      have hdiv := div_le_div_of_nonneg_right hsub (le_of_lt hpos)
      have hne : ((2 : ℚ) ^ r) ≠ 0 := ne_of_gt hpos
      have hrw : ((2 : ℚ) ^ r - 1) / (2 : ℚ) ^ r = 1 - (1 : ℚ) / (2 : ℚ) ^ r := by
        field_simp [hne]
      rwa [hrw] at hdiv
    linarith

end PNP.Papa85StochasticGameCore
