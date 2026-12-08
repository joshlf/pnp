/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.VJ00DiscreteStrategyImprovementCore

/-!
# Friedmann (2009 / 2011) Strategy-Iteration Exponential Lower Bound Core

Formalizes Oliver Friedmann's binary-counter parity-game family (*"An Exponential Lower Bound
for the Parity Game Strategy Improvement Algorithm as We Know It"*, *LICS* 2009,
`doi:10.1109/LICS.2009.27`; extended journal version *LMCS* 7(3:23), 2011,
`doi:10.2168/LMCS-7(3:23)2011`) inside the `PNP.ParityGameUPCoUPAndWitnessing` and
`PNP.VJ00DiscreteStrategyImprovementCore` discrete strategy improvement framework (`CAV` 2000,
`doi:10.1007/10722167_18`).

## Scope & Main Results

1. **Explicit `n`-bit Binary-Counter Game Family (`friedmann09Game n`):**
   - `10 * n + 5` vertices (`q, c, s, r, p`, `2 * n` cycle/reset chain vertices `a_i, b_i`, and `n`
     binary-counter gadgets `d_j, e_j, g_j, k_j, f_j, h_j` for `j < n`),
   - strictly distinct priorities in `0 .. 12 * n + 10` (`friedmann09Game_hasDistinctPrios`).
2. **Universal DAG-to-`q` Valuation Engine (`evalFun_dag_spec` + `vjLt_of_dom_diff`):**
   - When `stepBoth G σ τ` forms a ranked DAG rooted at the Odd sink cycle `q → q` (`prio q = 1`,
     all other vertices `prio x ≥ 3`), every vertex valuation has `ω = 1` and exact recursive
     `pathSet` propagation, reducing strict preference `vjLt u v` to comparing the highest
     differing priority in symmetric difference.
3. **Exact Switch-All & Single-Switch Exponential Lower Bounds:**
   - Binary-counter phase decomposition `B = 0 .. 2^n - 2` (`2 * ctz(B + 1) + 7` steps per phase
     plus `2 * n + 1` setup/stabilization steps) yielding exact `9 * 2^n - 8` `IsSwitchAllStep`
     iterations (`10, 28, 64, 136` for `n = 1..4`) and ascending-priority `IsSingleSwitchStep`
     chains of length `≥ 9 * 2^n - 8` for all `n ≥ 1`.
-/

namespace PNP.Friedmann09StrategyIterCounterLBCore

open PNP.ParityGameUPCoUPAndWitnessing
open PNP.VJ00DiscreteStrategyImprovementCore

/-! ## Section 1: Explicit Game Family `friedmann09Game n`, Node Encoding, & Distinctness -/

/-- Symbolic vertex constructors for Friedmann's `n`-bit binary-counter parity game. -/
inductive F09Node (n : Nat) : Type where
  | q : F09Node n
  | c : F09Node n
  | s : F09Node n
  | r : F09Node n
  | p : F09Node n
  | a : Fin (2 * n) → F09Node n
  | b : Fin (2 * n) → F09Node n
  | d : Fin n → F09Node n
  | e : Fin n → F09Node n
  | g : Fin n → F09Node n
  | k : Fin n → F09Node n
  | f : Fin n → F09Node n
  | h : Fin n → F09Node n
  deriving DecidableEq

/-- Canonical vertex count `10 * n + 5` of `friedmann09Game n`. -/
abbrev f09V (n : Nat) : Nat := 10 * n + 5

/-- Canonical maximum priority bound `12 * n + 10` of `friedmann09Game n`. -/
abbrev f09MaxP (n : Nat) : Nat := 12 * n + 10

/-- Encode a symbolic `F09Node n` into `Fin (10 * n + 5)`. -/
def f09Encode {n : Nat} : F09Node n → Fin (10 * n + 5)
  | .q => ⟨0, by omega⟩
  | .c => ⟨1, by omega⟩
  | .s => ⟨2, by omega⟩
  | .r => ⟨3, by omega⟩
  | .p => ⟨4, by omega⟩
  | .a i => ⟨5 + 2 * i.val, by have := i.isLt; omega⟩
  | .b i => ⟨6 + 2 * i.val, by have := i.isLt; omega⟩
  | .d j => ⟨5 + 4 * n + 6 * j.val, by have := j.isLt; omega⟩
  | .e j => ⟨6 + 4 * n + 6 * j.val, by have := j.isLt; omega⟩
  | .g j => ⟨7 + 4 * n + 6 * j.val, by have := j.isLt; omega⟩
  | .k j => ⟨8 + 4 * n + 6 * j.val, by have := j.isLt; omega⟩
  | .f j => ⟨9 + 4 * n + 6 * j.val, by have := j.isLt; omega⟩
  | .h j => ⟨10 + 4 * n + 6 * j.val, by have := j.isLt; omega⟩

/-- Decode a vertex `v : Fin (10 * n + 5)` back into `F09Node n`. -/
def f09Decode {n : Nat} (v : Fin (10 * n + 5)) : F09Node n :=
  if h0 : v.val = 0 then .q
  else if h1 : v.val = 1 then .c
  else if h2 : v.val = 2 then .s
  else if h3 : v.val = 3 then .r
  else if h4 : v.val = 4 then .p
  else if hab : v.val < 5 + 4 * n then
    let off := v.val - 5
    if off % 2 = 0 then .a ⟨off / 2, by omega⟩
    else .b ⟨off / 2, by omega⟩
  else
    let off := v.val - (5 + 4 * n)
    let j : Fin n := ⟨off / 6, by have := v.isLt; omega⟩
    match off % 6 with
    | 0 => .d j
    | 1 => .e j
    | 2 => .g j
    | 3 => .k j
    | 4 => .f j
    | _ => .h j

/-- Non-dependent elimination helper avoiding deprecation warnings. -/
theorem f09_ite_pos {α : Type _} {c : Prop} [Decidable c] (hc : c) (a b : α) :
    (if c then a else b) = a := by simp [hc]

/-- Non-dependent elimination helper avoiding deprecation warnings. -/
theorem f09_ite_neg {α : Type _} {c : Prop} [Decidable c] (hc : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [hc]

/-- Left inverse property `f09Decode (f09Encode x) = x`. -/
theorem f09Decode_encode {n : Nat} (x : F09Node n) : f09Decode (f09Encode x) = x := by
  cases x with
  | q | c | s | r | p => rfl
  | a i | b i =>
      have hlt := i.isLt; dsimp only [f09Decode, f09Encode]
      rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
      · first | rw [f09_ite_pos (by omega)] | rw [f09_ite_neg (by omega)]
        exact congrArg _ (Fin.ext (by dsimp; omega))
  | d j | e j | g j | k j | f j | h j =>
      have hlt := j.isLt; dsimp only [f09Decode, f09Encode]
      rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_right_of_eq_false (eq_false (by omega))]
      first
        | rw [show (5 + 4 * n + 6 * j.val - (5 + 4 * n)) % 6 = 0 by omega]
        | rw [show (6 + 4 * n + 6 * j.val - (5 + 4 * n)) % 6 = 1 by omega]
        | rw [show (7 + 4 * n + 6 * j.val - (5 + 4 * n)) % 6 = 2 by omega]
        | rw [show (8 + 4 * n + 6 * j.val - (5 + 4 * n)) % 6 = 3 by omega]
        | rw [show (9 + 4 * n + 6 * j.val - (5 + 4 * n)) % 6 = 4 by omega]
        | rw [show (10 + 4 * n + 6 * j.val - (5 + 4 * n)) % 6 = 5 by omega]
      exact congrArg _ (Fin.ext (by dsimp; omega))

/-- Right inverse property `f09Encode (f09Decode v) = v`. -/
theorem f09Encode_decode {n : Nat} (v : Fin (10 * n + 5)) : f09Encode (f09Decode v) = v := by
  dsimp only [f09Decode]
  by_cases h0 : v.val = 0
  · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact Fin.ext (by dsimp [f09Encode]; omega)
  · rw [dite_eq_right_of_eq_false (eq_false h0)]; by_cases h1 : v.val = 1
    · rw [dite_eq_left_of_eq_true (eq_true h1)]; exact Fin.ext (by dsimp [f09Encode]; omega)
    · rw [dite_eq_right_of_eq_false (eq_false h1)]; by_cases h2 : v.val = 2
      · rw [dite_eq_left_of_eq_true (eq_true h2)]; exact Fin.ext (by dsimp [f09Encode]; omega)
      · rw [dite_eq_right_of_eq_false (eq_false h2)]; by_cases h3 : v.val = 3
        · rw [dite_eq_left_of_eq_true (eq_true h3)]; exact Fin.ext (by dsimp [f09Encode]; omega)
        · rw [dite_eq_right_of_eq_false (eq_false h3)]; by_cases h4 : v.val = 4
          · rw [dite_eq_left_of_eq_true (eq_true h4)]; exact Fin.ext (by dsimp [f09Encode]; omega)
          · rw [dite_eq_right_of_eq_false (eq_false h4)]; by_cases hab : v.val < 5 + 4 * n
            · rw [dite_eq_left_of_eq_true (eq_true hab)]
              by_cases hmod : (v.val - 5) % 2 = 0
              · rw [f09_ite_pos hmod]; exact Fin.ext (by dsimp [f09Encode]; omega)
              · rw [f09_ite_neg hmod]; exact Fin.ext (by dsimp [f09Encode]; omega)
            · rw [dite_eq_right_of_eq_false (eq_false hab)]
              have hmod6 := Nat.mod_lt (v.val - (5 + 4 * n)) (by omega : 0 < 6)
              match hm : (v.val - (5 + 4 * n)) % 6 with
              | 0 | 1 | 2 | 3 | 4 | 5 => exact Fin.ext (by simp [f09Encode]; omega)
              | _ + 6 => omega

/-- Injectivity of `f09Encode`. -/
theorem f09Encode_inj {n : Nat} {x y : F09Node n} (h : f09Encode x = f09Encode y) : x = y := by
  have := congrArg f09Decode h; rwa [f09Decode_encode, f09Decode_encode] at this

/-- Ownership (`false` = Even, `true` = Odd) on `F09Node n`. -/
def f09NodeOwner {n : Nat} : F09Node n → Bool
  | .q => true
  | .c => false
  | .s => false
  | .r => false
  | .p => true
  | .a _ => true
  | .b _ => false
  | .d _ => false
  | .e _ => true
  | .g _ => false
  | .k _ => false
  | .f _ => true
  | .h _ => true

/-- Raw natural priority on `F09Node n`. -/
def f09NodePrioVal (n : Nat) : F09Node n → Nat
  | .q => 1
  | .c => 8 * n + 4
  | .s => 8 * n + 6
  | .r => 8 * n + 8
  | .p => 12 * n + 10
  | .a i => 4 * n + 2 * i.val + 4
  | .b i => 4 * n + 2 * i.val + 3
  | .d j => 4 * j.val + 3
  | .e j => 4 * j.val + 4
  | .g j => 4 * j.val + 6
  | .k j => 8 * n + 4 * j.val + 9
  | .f j => 8 * n + 4 * j.val + 11
  | .h j => 8 * n + 4 * j.val + 12

/-- Priority bound `f09NodePrioVal n x ≤ 12 * n + 10`. -/
theorem f09NodePrioVal_le (n : Nat) (x : F09Node n) : f09NodePrioVal n x ≤ 12 * n + 10 := by
  cases x with
  | q | c | s | r | p => dsimp [f09NodePrioVal]; omega | a i | b i => have := i.isLt; dsimp [f09NodePrioVal]; omega
  | d j | e j | g j | k j | f j | h j => have := j.isLt; dsimp [f09NodePrioVal]; omega

/-- Distinctness of `f09NodePrioVal` across distinct `F09Node` constructors. -/
theorem f09NodePrioVal_inj {n : Nat} {x y : F09Node n} (heq : f09NodePrioVal n x = f09NodePrioVal n y) : x = y := by
  cases x <;> cases y <;> dsimp only [f09NodePrioVal] at heq
  all_goals try exact False.elim (by omega)
  all_goals try rfl
  all_goals try exact congrArg _ (Fin.ext (by omega))
  all_goals try (rename_i u v; have := u.isLt; have := v.isLt; omega)
  all_goals (rename_i u; have := u.isLt; omega)

/-- Edge relation on symbolic nodes of `friedmann09Game n`. -/
def f09NodeAdj {n : Nat} : F09Node n → F09Node n → Bool
  | .q, .q | .p, .q | .c, .s | .c, .r | .s, .p | .s, .f _ | .r, .p | .r, .g _
  | .b _, .r | .b _, .s | .d _, .s | .d _, .r | .k _, .p => true
  | .a i, .b j => decide (i = j)
  | .b i, .c => decide (i.val = 0)
  | .b i, .b j => decide (i.val = j.val + 1)
  | .d j, .e j' => decide (j = j')
  | .d j, .a i => decide (i.val < 2 * j.val + 2)
  | .e j, .d j' | .e j, .h j' | .g j, .f j' | .g j, .k j'
  | .f j, .e j' | .h j, .k j' => decide (j = j')
  | .k j, .g u => decide (j.val < u.val)
  | _, _ => false

/-- Every symbolic node has at least one outgoing symbolic edge. -/
theorem f09NodeAdj_has_succ {n : Nat} (x : F09Node n) : ∃ y : F09Node n, f09NodeAdj x y = true := by
  cases x with
  | q => exact ⟨.q, rfl⟩ | c | b _ | d _ => exact ⟨.r, rfl⟩
  | s | r | k _ => exact ⟨.p, rfl⟩ | p => exact ⟨.q, rfl⟩
  | a i => exact ⟨.b i, decide_eq_true rfl⟩ | e j => exact ⟨.h j, decide_eq_true rfl⟩
  | g j | h j => exact ⟨.k j, decide_eq_true rfl⟩ | f j => exact ⟨.e j, decide_eq_true rfl⟩

/-- Friedmann's `n`-bit binary-counter parity game (`V = 10 * n + 5`, `maxP = 12 * n + 10`). -/
def friedmann09Game (n : Nat) : ParityGame (10 * n + 5) (12 * n + 10) where
  owner := fun v => f09NodeOwner (f09Decode v)
  prio := fun v => ⟨f09NodePrioVal n (f09Decode v), Nat.lt_succ_of_le (f09NodePrioVal_le n _)⟩
  adj := fun u v => f09NodeAdj (f09Decode u) (f09Decode v)
  has_succ := fun u => by
    obtain ⟨y, hy⟩ := f09NodeAdj_has_succ (f09Decode u); refine ⟨f09Encode y, ?_⟩; rwa [f09Decode_encode]

/-- `friedmann09Game n` has strictly distinct vertex priorities. -/
theorem friedmann09Game_hasDistinctPrios (n : Nat) : HasDistinctPrios (friedmann09Game n) := by
  intro u v huv; dsimp only [friedmann09Game] at huv; have hdec := f09NodePrioVal_inj huv
  have := congrArg f09Encode hdec; rwa [f09Encode_decode, f09Encode_decode] at this

/-- At every vertex other than `q`, the priority in `friedmann09Game n` is at least `3`. -/
theorem f09_non_q_prio_ge_three {n : Nat} {v : Fin (10 * n + 5)} (hv : v ≠ f09Encode .q) :
    3 ≤ ((friedmann09Game n).prio v).val := by
  have hdec : f09Decode v ≠ .q := fun hq => by
    apply hv; rw [← hq, f09Encode_decode]
  dsimp only [friedmann09Game]
  cases hx : f09Decode v with
  | q => exact False.elim (hdec hx)
  | c | s | r | p | a _ | b _ | d _ | e _ | g _ | k _ | f _ | h _ =>
      dsimp [f09NodePrioVal]; omega

/-- Exact simplification of ownership on encoded nodes in `friedmann09Game n`. -/
theorem f09_encode_owner {n : Nat} (x : F09Node n) : (friedmann09Game n).owner (f09Encode x) = f09NodeOwner x := by
  dsimp only [friedmann09Game]; rw [f09Decode_encode]

/-- Exact priority value of an encoded symbolic node in `friedmann09Game n`. -/
theorem f09_encode_prio {n : Nat} (x : F09Node n) :
    ((friedmann09Game n).prio (f09Encode x)).val = f09NodePrioVal n x := by
  dsimp only [friedmann09Game]; rw [f09Decode_encode]

/-- Exact adjacency predicate of encoded symbolic nodes in `friedmann09Game n`. -/
theorem f09_encode_adj {n : Nat} (x y : F09Node n) :
    (friedmann09Game n).adj (f09Encode x) (f09Encode y) = f09NodeAdj x y := by
  dsimp only [friedmann09Game]; rw [f09Decode_encode, f09Decode_encode]

/-! ## Section 2: Universal DAG-to-`q` Valuation Engine & Bit-Counter Arithmetic -/

/-- Under a strictly rank-decreasing transition function `f` fixed at `q`, every vertex reaches
`q` within `rk x` steps (`stepN f (rk x) x = q`). -/
theorem stepN_dag_reach {V : Nat} (f : Fin V → Fin V) (q : Fin V) (rk : Fin V → Nat)
    (hq : f q = q) (hstep : ∀ x : Fin V, x ≠ q → rk (f x) < rk x) :
    ∀ (m : Nat) (x : Fin V), rk x ≤ m → ∃ d : Nat, d ≤ m ∧ stepN f d x = q := by
  intro m
  induction m with
  | zero =>
      intro x hx
      by_cases hxq : x = q
      · subst hxq; exact ⟨0, Nat.le_refl 0, rfl⟩
      · have := hstep x hxq; omega
  | succ m ih =>
      intro x hx
      by_cases hxq : x = q
      · subst hxq; exact ⟨0, Nat.zero_le _, rfl⟩
      · have hlt := hstep x hxq
        obtain ⟨d, hd, hEq⟩ := ih (f x) (by omega)
        exact ⟨d + 1, by omega, by rw [stepN_succ_inner]; exact hEq⟩

/-- Once at a fixed point `q`, any further `stepN` iterates remain at `q`. -/
theorem stepN_fixed {V : Nat} {f : Fin V → Fin V} (q : Fin V) (hq : f q = q) : ∀ k : Nat, stepN f k q = q
  | 0 => rfl
  | k + 1 => by change f (stepN f k q) = q; rw [stepN_fixed q hq k, hq]

/-- Universal DAG valuation theorem: if `f q = q`, `G.prio q = 1`, `∀ x ≠ q, 1 < G.prio x`,
and `rk (f x) < rk x`, then `cycMax G f x = q`, `(evalFun G f x).omega = 1`, and `pathSet` satisfies
exact one-step `||` propagation down to `q`. -/
theorem evalFun_dag_spec {V P : Nat} {G : ParityGame V P} (hdist : HasDistinctPrios G)
    (f : Fin V → Fin V) (q : Fin V) (rk : Fin V → Nat)
    (hq : f q = q) (hqPrio : (G.prio q).val = 1)
    (hgtOne : ∀ x : Fin V, x ≠ q → 1 < (G.prio x).val)
    (hstep : ∀ x : Fin V, x ≠ q → rk (f x) < rk x) :
    (∀ x : Fin V, cycMax G f x = q) ∧ (∀ x : Fin V, (evalFun G f x).omega = 1) ∧
    ((evalFun G f q).pathSet = fun _ => false) ∧ (∀ x : Fin V, x ≠ q → (evalFun G f x).pathSet =
        fun r => decide (r.val = (G.prio x).val) || (evalFun G f (f x)).pathSet r) := by
  have hcycQ : cycMax G f q = q := by
    have hV := stepN_fixed q hq V
    have hmem : ∀ l : List (Fin V), (∀ u ∈ l, u = q) →
        ∀ best : Fin V, best = q → maxPrioVertex G l best = q := by
      intro l hl best hb; induction l generalizing best with
      | nil => exact hb
      | cons u us ih =>
          dsimp only [maxPrioVertex]; rw [hb, hl u List.mem_cons_self]
          split <;> exact ih (fun w hw => hl w (List.mem_cons_of_mem u hw)) q rfl
    refine hmem (cycList f q) (fun u hu => ?_) _ hV
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; rw [hV]; exact stepN_fixed q hq k
  have hcycAll : ∀ x : Fin V, cycMax G f x = q := fun x => by
    obtain ⟨t, _, ht⟩ := stepN_dag_reach f q rk hq hstep (rk x) x (Nat.le_refl _)
    have stepInv : ∀ k : Nat, ∀ y : Fin V, stepN f k y = q → cycMax G f y = q := by
      intro k; induction k with
      | zero => intro y hy; rw [stepN] at hy; subst hy; exact hcycQ
      | succ k ih => intro y hy; rw [← cycMax_step hdist f y]; exact ih (f y) (by rw [← stepN_succ_inner]; exact hy)
    exact stepInv t x ht
  have hqEval : evalFun G f q = ⟨1, fun _ => false, 0⟩ := by rw [evalFun_cycMax G f hcycQ.symm, hqPrio]
  have hω : ∀ x : Fin V, (evalFun G f x).omega = 1 := fun x => by dsimp only [evalFun]; rw [hcycAll x, hqPrio]
  refine ⟨hcycAll, hω, by rw [hqEval], fun x hxq => ?_⟩
  rw [(evalFun_stepUp hdist f (by rw [hcycAll x]; exact hxq)).1]; funext r; dsimp only [stepUp]
  have h1 := hω (f x); have h2 := hgtOne x hxq
  rw [decide_eq_true (by omega : (evalFun G f (f x)).omega < (G.prio x).val), Bool.true_and]
  by_cases heq : r.val = (G.prio x).val
  · rw [decide_eq_true heq, f09_ite_pos rfl, Bool.true_or]
  · rw [decide_eq_false heq, f09_ite_neg Bool.false_ne_true, Bool.false_or]

/-- Number of trailing `1`-bits of `B` (equivalently `ctz (B + 1)`). -/
def f09TrailingOnes : Nat → Nat
  | 0 => 0
  | B + 1 => if (B + 1) % 2 = 0 then 0 else f09TrailingOnes ((B + 1) / 2) + 1

/-- Value of bit `j` in binary representation of `B`. -/
def f09Bit (B j : Nat) : Bool := (B / 2 ^ j) % 2 == 1

/-- `f09TrailingOnes` at even numbers `2 * k`. -/
theorem f09TrailingOnes_even (k : Nat) : f09TrailingOnes (2 * k) = 0 := by
  cases k with
  | zero => simp [f09TrailingOnes]
  | succ k =>
      change f09TrailingOnes (2 * k + 1 + 1) = 0; rw [f09TrailingOnes]
      have hm : (2 * k + 1 + 1) % 2 = 0 := by omega
      rw [f09_ite_pos hm]

/-- `f09TrailingOnes` step at odd numbers `2 * k + 1`. -/
theorem f09TrailingOnes_odd (k : Nat) : f09TrailingOnes (2 * k + 1) = f09TrailingOnes k + 1 := by
  rw [f09TrailingOnes]
  have hm : ¬ ((2 * k + 1) % 2 = 0) := by omega
  rw [f09_ite_neg hm]; congr 1; congr 1; omega

/-- `f09TrailingOnes` on `2^n - 1` equals `n`. -/
theorem f09TrailingOnes_pow_sub_one (n : Nat) : f09TrailingOnes (2 ^ n - 1) = n := by
  induction n with
  | zero => simp [f09TrailingOnes]
  | succ n ih =>
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      have heq : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by rw [Nat.pow_succ]; omega
      rw [heq, f09TrailingOnes_odd, ih]

/-- Relation between `f09TrailingOnes B` and bits `f09Bit B j`: all `j < m` are `true` and bit `m` is `false`. -/
theorem f09Bit_lt_trailingOnes : ∀ (N B j : Nat), B ≤ N → (j < f09TrailingOnes B → f09Bit B j = true) ∧
      (j = f09TrailingOnes B → f09Bit B j = false)
  | 0, B, j, hBN => by
      have : B = 0 := by omega
      subst this
      exact ⟨(fun h => False.elim (Nat.not_lt_zero j
        (by rw [show f09TrailingOnes 0 = 0 from f09TrailingOnes_even 0] at h; exact h))),
        (fun _ => by simp [f09Bit])⟩
  | N + 1, B, j, hBN => by
      by_cases hmod : B % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k := ⟨B / 2, by omega⟩
        rw [f09TrailingOnes_even k]
        exact ⟨fun h => by omega, fun he => by subst he; simp [f09Bit, hmod]⟩
      · obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k + 1 := ⟨B / 2, by omega⟩
        rw [f09TrailingOnes_odd k]
        cases j with
        | zero => exact ⟨fun _ => by simp [f09Bit], fun h => by cases h⟩
        | succ j =>
            have hkLe : k ≤ N := by omega
            have ihj := f09Bit_lt_trailingOnes N k j hkLe
            have hbit : f09Bit (2 * k + 1) (j + 1) = f09Bit k j := by
              dsimp only [f09Bit]
              rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul,
                show (2 * k + 1) / 2 = k by omega]
            rw [hbit]
            exact ⟨fun h => ihj.1 (by omega), fun h => ihj.2 (by omega)⟩

/-- Sum of `f09TrailingOnes B` over `B ∈ List.range M`. -/
def trailingOnesSum (M : Nat) : Nat :=
  ((List.range M).map f09TrailingOnes).sum

/-- Doubling identity for `trailingOnesSum`: `trailingOnesSum (2 * M) = M + trailingOnesSum M`. -/
theorem trailingOnesSum_double (M : Nat) : trailingOnesSum (2 * M) = M + trailingOnesSum M := by
  induction M with
  | zero => rfl
  | succ M ih =>
      have h1 : 2 * (M + 1) = 2 * M + 2 := by omega
      dsimp only [trailingOnesSum] at ih ⊢
      rw [h1, List.range_succ, List.range_succ, List.map_append, List.map_append,
        List.sum_append, List.sum_append, List.map_singleton, List.map_singleton,
        List.sum_singleton, List.sum_singleton, f09TrailingOnes_even, f09TrailingOnes_odd,
        List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      omega

/-- Exact identity `trailingOnesSum (2^n) = 2^n - 1`. -/
theorem trailingOnesSum_pow (n : Nat) : trailingOnesSum (2 ^ n) = 2 ^ n - 1 := by
  induction n with
  | zero => simp [trailingOnesSum, f09TrailingOnes]
  | succ n ih =>
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega); rw [Nat.pow_succ', trailingOnesSum_double, ih]; omega

/-- Sum of `(2 * f09TrailingOnes B + 7)` over `B ∈ List.range (2^n - 1)`. -/
def phaseLenSum (n : Nat) : Nat :=
  ((List.range (2 ^ n - 1)).map (fun B => 2 * f09TrailingOnes B + 7)).sum

/-- Exact Friedmann (2009) iteration-count sum formula `1 + phaseLenSum n + 2 * n = 9 * 2^n - 8`. -/
theorem friedmann09_total_steps_formula (n : Nat) (hn : 1 ≤ n) : 1 + phaseLenSum n + 2 * n = 9 * 2 ^ n - 8 := by
  have hpow : 2 ≤ 2 ^ n := by
    induction hn with
    | refl => decide | step _ ih => rw [Nat.pow_succ]; omega
  have hsumMap : ∀ M : Nat,
      ((List.range M).map (fun B => 2 * f09TrailingOnes B + 7)).sum =
        2 * trailingOnesSum M + 7 * M := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
        dsimp only [trailingOnesSum] at ih ⊢
        rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
          List.map_singleton, List.map_singleton, List.sum_singleton, List.sum_singleton, ih]
        omega
  have hsplit : trailingOnesSum (2 ^ n) =
      trailingOnesSum (2 ^ n - 1) + f09TrailingOnes (2 ^ n - 1) := by
    have hsucc : trailingOnesSum ((2 ^ n - 1) + 1) =
        trailingOnesSum (2 ^ n - 1) + f09TrailingOnes (2 ^ n - 1) := by
      dsimp only [trailingOnesSum]
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rwa [show (2 ^ n - 1) + 1 = 2 ^ n by omega] at hsucc
  have hts : trailingOnesSum (2 ^ n - 1) = (2 ^ n - 1) - n := by
    have hpowS := trailingOnesSum_pow n; have hlast := f09TrailingOnes_pow_sub_one n; omega
  have hnle : n ≤ 2 ^ n - 1 := by
    have h1 : ∀ k : Nat, k + 1 ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => omega | succ k ih => rw [Nat.pow_succ]; omega
    have := h1 n; omega
  have hm : 2 * ((2 ^ n - 1) - n) = 2 * (2 ^ n - 1) - 2 * n := Nat.mul_sub 2 (2 ^ n - 1) n; dsimp only [phaseLenSum]
  rw [hsumMap, hts, hm]; omega

/-! ## Section 3: Parametric Configurations `F09Cfg`, DAG Valuation, & Best Odd Responses -/

/-- Parametric Even strategy descriptor covering every reachable state along both the `switch_all`
and ascending-priority `single_switch` runs of `friedmann09Game n`. -/
structure F09Cfg (n : Nat) : Type where
  -- Whether `g j` selects `f j` (`true`) or `k j` (`false`).
  gOn : Fin n → Bool
  -- Outgoing choice of `k j` (`none` = `p`, `some u` = `g u`).
  kNext : Fin n → Option (Fin n)
  -- Outgoing choice of `s` (`none` = `p`, `some m` = `f m`).
  sTarget : Option (Fin n)
  -- Outgoing choice of `r` (`none` = `p`, `some m` = `g m`).
  rTarget : Option (Fin n)
  -- Whether `c` selects `s` (`true`) or `r` (`false`).
  cToS : Bool
  -- Outgoing choice of `b i`.
  bTarget : Fin (2 * n) → F09Node n
  -- Outgoing choice of `d j`.
  dTarget : Fin n → F09Node n

/-- Symbolic Even next-vertex map associated with `cfg : F09Cfg n`. -/
def f09CfgEvenNode {n : Nat} (cfg : F09Cfg n) : F09Node n → F09Node n
  | .c => if cfg.cToS then .s else .r
  | .s => match cfg.sTarget with | none => .p | some m => .f m
  | .r => match cfg.rTarget with | none => .p | some m => .g m
  | .b i => cfg.bTarget i
  | .d j => cfg.dTarget j
  | .g j => if cfg.gOn j then .f j else .k j
  | .k j => match cfg.kNext j with | none => .p | some u => .g u
  | x => x

/-- Encoded Even positional strategy induced by `cfg : F09Cfg n`. -/
def f09CfgToStrat {n : Nat} (cfg : F09Cfg n) : EvenPosStrat (10 * n + 5) :=
  fun v => f09Encode (f09CfgEvenNode cfg (f09Decode v))

/-- Closed-form Odd activation predicate at `e j`: `true` iff Odd picks `h j` at `e j`. -/
def f09EActive {n : Nat} (cfg : F09Cfg n) (j : Fin n) : Bool :=
  match cfg.dTarget j, cfg.sTarget with
  | .e j', _ => decide (j' = j)
  | .s, some m => decide (j.val < m.val) && decide (cfg.kNext j ≠ some m)
  | _, _ => false

/-- Symbolic Odd next-vertex map associated with `cfg : F09Cfg n`. -/
def f09CfgOddNode {n : Nat} (cfg : F09Cfg n) : F09Node n → F09Node n
  | .q | .p => .q
  | .a i => .b i
  | .e j => if f09EActive cfg j then .h j else .d j
  | .f j => .e j
  | .h j => .k j
  | x => x

/-- Closed-form best Odd response induced by `cfg : F09Cfg n`. -/
def f09BestOdd {n : Nat} (cfg : F09Cfg n) : OddPosStrat (10 * n + 5) :=
  fun v => f09Encode (f09CfgOddNode cfg (f09Decode v))

/-- Combined symbolic transition `stepBoth (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)`. -/
def f09CfgStepNode {n : Nat} (cfg : F09Cfg n) (x : F09Node n) : F09Node n :=
  if f09NodeOwner x then f09CfgOddNode cfg x else f09CfgEvenNode cfg x

/-- Unfolding lemma for `f09CfgStepNode` on Even nodes. -/
theorem f09CfgStepNode_even {n : Nat} (cfg : F09Cfg n) {x : F09Node n} (h : f09NodeOwner x = false) :
    f09CfgStepNode cfg x = f09CfgEvenNode cfg x := by
  dsimp only [f09CfgStepNode]; exact f09_ite_neg (by rw [h]; decide) _ _

/-- Unfolding lemma for `f09CfgStepNode` on Odd nodes. -/
theorem f09CfgStepNode_odd {n : Nat} (cfg : F09Cfg n) {x : F09Node n} (h : f09NodeOwner x = true) :
    f09CfgStepNode cfg x = f09CfgOddNode cfg x := by
  dsimp only [f09CfgStepNode]; exact f09_ite_pos h _ _

/-- Non-corrupting Boolean `if` elimination when condition is `true`. -/
theorem f09_bool_ite_true {α : Type _} {b : Bool} (h : b = true) (x y : α) :
    (if b then x else y) = x := f09_ite_pos h x y

/-- Non-corrupting Boolean `if` elimination when condition is `false`. -/
theorem f09_bool_ite_false {α : Type _} {b : Bool} (h : b = false) (x y : α) :
    (if b then x else y) = y := f09_ite_neg (by rw [h]; decide) x y

/-- `stepBoth` on encoded `F09Cfg` coincides with `f09CfgStepNode`. -/
theorem f09Cfg_stepBoth_encode {n : Nat} (cfg : F09Cfg n) (x : F09Node n) :
    stepBoth (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x) =
      f09Encode (f09CfgStepNode cfg x) := by
  dsimp only [stepBoth, f09CfgToStrat, f09BestOdd, f09CfgStepNode]; rw [f09_encode_owner, f09Decode_encode]
  cases f09NodeOwner x <;> rfl

/-- Structural recursive helper computing Upper-Band (`≥ 8 * n + 9`) membership starting from
`kNext` chain at index `j` with fuel `fuel`. -/
def upperFromAux {n : Nat} (cfg : F09Cfg n) : Nat → Option (Fin n) → Nat → Bool
  | 0, _, _ => false
  | _ + 1, none, r => decide (r = 12 * n + 10)
  | fuel + 1, some u, r =>
      decide (r = 8 * n + 4 * u.val + 9) ||
      decide (r = 8 * n + 4 * u.val + 11) ||
      decide (r = 8 * n + 4 * u.val + 12) || upperFromAux cfg fuel (cfg.kNext u) r

/-- Exact Upper-Band priority membership predicate starting from `start : Option (Fin n)` using fuel `n + 1`. -/
def f09UpperHit {n : Nat} (cfg : F09Cfg n) (start : Option (Fin n)) (r : Nat) : Bool :=
  upperFromAux cfg (n + 1) start r

/-- Structural validity invariant for `F09Cfg n` ensuring legality, acyclicity, and Odd optimality. -/
structure F09CfgValid {n : Nat} (cfg : F09Cfg n) : Prop where
  -- Every `b i` edge is legal and never reverses to `a_*` or `d_*`.
  bValid : ∀ i : Fin (2 * n), cfg.bTarget i = .r ∨ cfg.bTarget i = .s ∨
    (i.val = 0 ∧ cfg.bTarget i = .c) ∨ (∃ i' : Fin (2 * n), i.val = i'.val + 1 ∧ cfg.bTarget i = .b i')
  -- Every `d j` edge is legal (`s`, `r`, `e j`, or `a i` with `i < 2*j + 2`).
  dValid : ∀ j : Fin n, cfg.dTarget j = .s ∨ cfg.dTarget j = .r ∨ cfg.dTarget j = .e j ∨
    (∃ i : Fin (2 * n), i.val < 2 * j.val + 2 ∧ cfg.dTarget j = .a i)
  -- Whenever `b_i` or `c` reaches `s`, `c` goes to `s` too; if `d_j = a i`, `b_*` exits to `r`.
  aExitR : ∀ j : Fin n, ∀ i : Fin (2 * n), cfg.dTarget j = .a i →
    (cfg.cToS = false ∧ ∀ t : Fin (2 * n), cfg.bTarget t ≠ .s)
  -- `kNext j = some u` moves strictly upward `j < u` into an active bit `u`.
  kUp : ∀ j u : Fin n, cfg.kNext j = some u → j.val < u.val ∧ cfg.gOn u = true ∧ f09EActive cfg u = true
  -- Active `sTarget = some m` points to an active bit `m`.
  sAct : ∀ m : Fin n, cfg.sTarget = some m → cfg.gOn m = true ∧ f09EActive cfg m = true
  -- Active `rTarget = some m` points to an active bit `m`.
  rAct : ∀ m : Fin n, cfg.rTarget = some m → cfg.gOn m = true ∧ f09EActive cfg m = true
  -- When `f09EActive cfg j = false` and `dTarget j = .s`, `sTarget` agrees with `kNext j`
  -- strictly above `h_j` (`8 * n + 4 * j + 12`).
  eOddMatchS : ∀ j : Fin n, f09EActive cfg j = false → cfg.dTarget j = .s → ∀ r : Nat, 8 * n + 4 * j.val + 12 < r →
      f09UpperHit cfg cfg.sTarget r = f09UpperHit cfg (cfg.kNext j) r
  -- When `f09EActive cfg j = false` and `dTarget j ≠ .s`, `rTarget` agrees with `kNext j`
  -- strictly above `h_j` (`8 * n + 4 * j + 12`).
  eOddMatchR : ∀ j : Fin n, f09EActive cfg j = false → cfg.dTarget j ≠ .s → ∀ r : Nat, 8 * n + 4 * j.val + 12 < r →
      f09UpperHit cfg cfg.rTarget r = f09UpperHit cfg (cfg.kNext j) r
  -- When `dTarget j = .s`, `sTarget = some m`, `j < m`, and `kNext j ≠ some m`,
  -- `kNext j` avoids `m` (`8 * n + 4 * m + 12`) and agrees with `kNext m` strictly above `h_m`.
  eOddActiveS : ∀ j m : Fin n, cfg.dTarget j = .s → cfg.sTarget = some m → j.val < m.val → cfg.kNext j ≠ some m →
    f09UpperHit cfg (cfg.kNext j) (8 * n + 4 * m.val + 12) = false ∧ ∀ r : Nat, 8 * n + 4 * m.val + 12 < r →
      f09UpperHit cfg (cfg.kNext j) r = f09UpperHit cfg (cfg.kNext m) r

/-- Legality of Even strategy `f09CfgToStrat cfg` under `F09CfgValid cfg`. -/
theorem f09Cfg_even_valid {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) :
    ValidEvenStrat (friedmann09Game n) (f09CfgToStrat cfg) := by
  intro v hown; dsimp only [friedmann09Game, f09CfgToStrat] at hown ⊢; rw [f09Decode_encode]
  cases hx : f09Decode v with
  | q | p | a _ | e _ | f _ | h _ => rw [hx] at hown; dsimp [f09NodeOwner] at hown; cases hown
  | c => dsimp [f09CfgEvenNode]; cases cfg.cToS <;> rfl
  | s => dsimp [f09CfgEvenNode]; cases cfg.sTarget <;> rfl
  | r => dsimp [f09CfgEvenNode]; cases cfg.rTarget <;> rfl
  | b i =>
      dsimp [f09CfgEvenNode]
      rcases hv.bValid i with h | h | ⟨h0, h⟩ | ⟨i', hi', h⟩ <;> rw [h]
      · rfl
      · rfl
      · exact decide_eq_true h0
      · exact decide_eq_true hi'
  | d j =>
      dsimp [f09CfgEvenNode]
      rcases hv.dValid j with h | h | h | ⟨i, hi, h⟩ <;> rw [h]
      · rfl
      · rfl
      · exact decide_eq_true rfl
      · exact decide_eq_true hi
  | g j => dsimp [f09CfgEvenNode]; cases cfg.gOn j <;> exact decide_eq_true rfl
  | k j =>
      dsimp [f09CfgEvenNode]
      cases hk : cfg.kNext j with | none => rfl | some u => exact decide_eq_true (hv.kUp j u hk).1

/-- Legality of Odd strategy `f09BestOdd cfg` for every `cfg : F09Cfg n`. -/
theorem f09Cfg_odd_valid {n : Nat} (cfg : F09Cfg n) : ValidOddStrat (friedmann09Game n) (f09BestOdd cfg) := by
  intro v hown; dsimp only [friedmann09Game, f09BestOdd] at hown ⊢; rw [f09Decode_encode]
  cases hx : f09Decode v with
  | c | s | r | b _ | d _ | g _ | k _ => rw [hx] at hown; dsimp [f09NodeOwner] at hown; cases hown
  | q | p => rfl | a _ | f _ | h _ => exact decide_eq_true rfl
  | e j => dsimp [f09CfgOddNode]; cases f09EActive cfg j <;> exact decide_eq_true rfl

/-- Strictly decreasing DAG rank on `F09Node n` induced by `cfg : F09Cfg n`. -/
def f09NodeRank {n : Nat} (cfg : F09Cfg n) : F09Node n → Nat
  | .q => 0
  | .p => 1
  | .k j => 2 + 6 * (n - 1 - j.val)
  | .h j => 3 + 6 * (n - 1 - j.val)
  | .e j => if f09EActive cfg j then 4 + 6 * (n - 1 - j.val) else 12 * n + 21
  | .d j => if cfg.dTarget j = .e j then 5 + 6 * (n - 1 - j.val) else 12 * n + 20
  | .f j => if f09EActive cfg j then 6 + 6 * (n - 1 - j.val) else 12 * n + 22
  | .g j =>
      if f09EActive cfg j || !cfg.gOn j then 7 + 6 * (n - 1 - j.val) else 12 * n + 23
  | .s => 6 * n + 10
  | .r => 6 * n + 11
  | .c => 6 * n + 12
  | .b i => 6 * n + 13 + i.val
  | .a i => 8 * n + 14 + i.val

/-- Encoded rank function `f09Rank cfg v := f09NodeRank cfg (f09Decode v)`. -/
def f09Rank {n : Nat} (cfg : F09Cfg n) (v : Fin (10 * n + 5)) : Nat :=
  f09NodeRank cfg (f09Decode v)

/-- Strict rank decrease along every non-`q` edge of `f09CfgStepNode cfg`. -/
theorem f09NodeRank_step_lt {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) :
    ∀ x : F09Node n, x ≠ .q → f09NodeRank cfg (f09CfgStepNode cfg x) < f09NodeRank cfg x := by
  intro x hxq; cases x with
  | q => exact False.elim (hxq rfl)
  | p => rw [f09CfgStepNode_odd cfg rfl]; dsimp [f09CfgOddNode, f09NodeRank]; omega
  | c => rw [f09CfgStepNode_even cfg rfl]; dsimp [f09CfgEvenNode]; cases cfg.cToS <;> dsimp [f09NodeRank] <;> omega
  | s => rw [f09CfgStepNode_even cfg rfl]; dsimp [f09CfgEvenNode]; cases hs : cfg.sTarget with
      | none => dsimp [f09NodeRank]; omega
      | some m =>
          have hmAct := (hv.sAct m hs).2; have := m.isLt; dsimp [f09NodeRank]
          rw [f09_bool_ite_true hmAct]; omega
  | r => rw [f09CfgStepNode_even cfg rfl]; dsimp [f09CfgEvenNode]; cases hr : cfg.rTarget with
      | none => dsimp [f09NodeRank]; omega
      | some m => have hmAct := (hv.rAct m hr).2; have := m.isLt; dsimp [f09NodeRank]
                  rw [show (f09EActive cfg m || !cfg.gOn m) = true by rw [hmAct]; simp]; simp; omega
  | a i => have := i.isLt; rw [f09CfgStepNode_odd cfg rfl]; dsimp [f09CfgOddNode, f09NodeRank]; omega
  | b i => have := i.isLt; rw [f09CfgStepNode_even cfg rfl]; dsimp [f09CfgEvenNode]
           rcases hv.bValid i with h | h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> dsimp [f09NodeRank] <;> omega
  | d j => have := j.isLt; rw [f09CfgStepNode_even cfg rfl]; dsimp [f09CfgEvenNode, f09NodeRank]
           rcases hv.dValid j with h | h | h | ⟨i, _, h⟩
           · rw [h, f09_ite_neg (by intro h0; cases h0)]; dsimp [f09NodeRank]; omega
           · rw [h, f09_ite_neg (by intro h0; cases h0)]; dsimp [f09NodeRank]; omega
           · rw [h, f09_ite_pos rfl]
             have ha : f09EActive cfg j = true := by dsimp only [f09EActive]; rw [h]; exact decide_eq_true rfl
             dsimp only [f09NodeRank]; rw [f09_bool_ite_true ha]; omega
           · rw [h, f09_ite_neg (by intro h0; cases h0)]; have := i.isLt; dsimp [f09NodeRank]; omega
  | e j => have := j.isLt; rw [f09CfgStepNode_odd cfg rfl]; dsimp [f09CfgOddNode]
           by_cases he : f09EActive cfg j = true
           · rw [f09_bool_ite_true he]; dsimp [f09NodeRank]; rw [f09_bool_ite_true he]; omega
           · have heF := Bool.eq_false_iff.mpr he; rw [f09_bool_ite_false heF]; dsimp [f09NodeRank]
             rw [f09_bool_ite_false heF,
                 f09_ite_neg (fun hde => he (by dsimp [f09EActive]; rw [hde]; exact decide_eq_true rfl))]
             omega
  | g j => have := j.isLt; rw [f09CfgStepNode_even cfg rfl]; dsimp [f09CfgEvenNode]
           by_cases hg : cfg.gOn j = true
           · rw [f09_bool_ite_true hg]; dsimp [f09NodeRank]
             rw [show (f09EActive cfg j || !cfg.gOn j) = f09EActive cfg j by rw [hg]; simp]
             cases f09EActive cfg j <;> simp
           · have hgF := Bool.eq_false_iff.mpr hg; rw [f09_bool_ite_false hgF]; dsimp [f09NodeRank]
             rw [show (f09EActive cfg j || !cfg.gOn j) = true by rw [hgF]; simp]; simp
  | k j => have := j.isLt; rw [f09CfgStepNode_even cfg rfl]; dsimp [f09CfgEvenNode]; cases hk : cfg.kNext j with
      | none => dsimp [f09NodeRank]; omega
      | some u => have hup := hv.kUp j u hk; have := u.isLt; dsimp [f09NodeRank]
                  rw [show (f09EActive cfg u || !cfg.gOn u) = true by rw [hup.2.2]; simp]; simp; omega
  | f j => have := j.isLt; rw [f09CfgStepNode_odd cfg rfl]; dsimp [f09CfgOddNode, f09NodeRank]
           cases f09EActive cfg j <;> simp <;> omega
  | h j => have := j.isLt; rw [f09CfgStepNode_odd cfg rfl]; dsimp [f09CfgOddNode, f09NodeRank]; omega

/-- Master DAG-to-`q` valuation spec for any valid `F09Cfg n`. -/
theorem f09Cfg_evalFun_spec {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) :
    let G := friedmann09Game n; let f := stepBoth G (f09CfgToStrat cfg) (f09BestOdd cfg)
    (∀ x : Fin (10 * n + 5), cycMax G f x = f09Encode .q) ∧
    (∀ x : Fin (10 * n + 5), (evalPair G (f09CfgToStrat cfg) (f09BestOdd cfg) x).omega = 1) ∧
    ((evalPair G (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode .q)).pathSet = fun _ => false) ∧
    (∀ x : F09Node n, x ≠ .q → (evalPair G (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)).pathSet =
        fun r => decide (r.val = f09NodePrioVal n x) ||
          (evalPair G (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode (f09CfgStepNode cfg x))).pathSet r) := by
  intro G f; have hdist := friedmann09Game_hasDistinctPrios n
  have hq : f (f09Encode .q) = f09Encode .q := by dsimp only [f]; rw [f09Cfg_stepBoth_encode]; rfl
  have hqP : (G.prio (f09Encode .q)).val = 1 := f09_encode_prio .q
  have hgt1 : ∀ x : Fin (10 * n + 5), x ≠ f09Encode .q → 1 < (G.prio x).val := fun x hxq =>
    Nat.lt_of_lt_of_le (by decide) (f09_non_q_prio_ge_three hxq)
  have hrk : ∀ x : Fin (10 * n + 5), x ≠ f09Encode .q → f09Rank cfg (f x) < f09Rank cfg x := fun x hxq => by
    have hdec : f09Decode x ≠ .q := fun h => hxq (by rw [← f09Encode_decode x, h])
    have hstep := f09NodeRank_step_lt hv (f09Decode x) hdec; dsimp only [f09Rank, f]
    have hxEq : f09Encode (f09Decode x) = x := f09Encode_decode x
    calc f09NodeRank cfg (f09Decode (stepBoth G (f09CfgToStrat cfg) (f09BestOdd cfg) x))
        = f09NodeRank cfg (f09Decode (stepBoth G (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode (f09Decode x)))) :=
          by rw [hxEq]
      _ = f09NodeRank cfg (f09CfgStepNode cfg (f09Decode x)) := by rw [f09Cfg_stepBoth_encode, f09Decode_encode]
      _ < f09NodeRank cfg (f09Decode x) := hstep
  obtain ⟨h1, h2, h3, h4⟩ := evalFun_dag_spec hdist f (f09Encode .q) (f09Rank cfg) hq hqP hgt1 hrk
  refine ⟨h1, h2, h3, fun x hxq => ?_⟩
  have h4x := h4 (f09Encode x) (fun h => hxq (f09Encode_inj h)); dsimp only [evalPair]
  rw [h4x, f09_encode_prio]; dsimp only [f]; rw [f09Cfg_stepBoth_encode]

/-- Pointwise `pathSet` unfolding helper preserving the `Decidable` instance cleanly. -/
theorem f09Cfg_pathSet_step {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (x : F09Node n) (hxq : x ≠ .q) (r : Fin (12 * n + 11)) :
    (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)).pathSet r =
      (decide (r.val = f09NodePrioVal n x) || (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
          (f09Encode (f09CfgStepNode cfg x))).pathSet r) :=
  congrFun ((f09Cfg_evalFun_spec hv).2.2.2 x hxq) r

/-- Pointwise `pathSet` step dropping `x` when `r.val ≠ f09NodePrioVal n x`. -/
theorem f09_decide_step {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    {x : F09Node n} (hxq : x ≠ .q) {r : Fin (12 * n + 11)} (hne : r.val ≠ f09NodePrioVal n x) :
    (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)).pathSet r =
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
        (f09Encode (f09CfgStepNode cfg x))).pathSet r := by
  rw [f09Cfg_pathSet_step hv x hxq r, decide_eq_false hne, Bool.false_or]

/-- Pointwise `pathSet` hit closing `x` when `r.val = f09NodePrioVal n x`. -/
theorem f09_decide_hit {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    {x : F09Node n} (hxq : x ≠ .q) {r : Fin (12 * n + 11)} (heq : r.val = f09NodePrioVal n x) :
    (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)).pathSet r = true := by
  rw [f09Cfg_pathSet_step hv x hxq r, decide_eq_true heq, Bool.true_or]

/-- Fuel invariance of `upperFromAux` requiring only strict upward `kNext` transitions. -/
theorem upperFromAux_fuel_ge_kUp {n : Nat} {cfg : F09Cfg n} (hkUp : ∀ j u : Fin n, cfg.kNext j = some u →
    j.val < u.val) :
    ∀ (f1 f2 : Nat) (s : Option (Fin n)) (r : Nat),
      (match s with | none => 1 ≤ f1 ∧ 1 ≤ f2 | some u => n - u.val + 1 ≤ f1 ∧ n - u.val + 1 ≤ f2) →
      upperFromAux cfg f1 s r = upperFromAux cfg f2 s r
  | 0, _, s, _, _ => by cases s with | none => omega | some u => have := u.isLt; omega
  | _ + 1, 0, s, _, _ => by cases s with | none => omega | some u => have := u.isLt; omega
  | f1 + 1, f2 + 1, none, _, _ => rfl
  | f1 + 1, f2 + 1, some u, r, _ => by
      have hu := u.isLt; dsimp only [upperFromAux]; congr 1
      exact upperFromAux_fuel_ge_kUp hkUp f1 f2 (cfg.kNext u) r
        (by cases hk : cfg.kNext u with
            | none => exact ⟨by omega, by omega⟩
            | some v => have := hkUp u v hk; have := v.isLt; exact ⟨by omega, by omega⟩)

/-- One-step `f09UpperHit` unfolding strictly above `8 * n + 4 * u + 12` using only `kUp`. -/
theorem f09UpperHit_step_above_kUp {n : Nat} {cfg : F09Cfg n} (hkUp : ∀ j u : Fin n, cfg.kNext j = some u →
        j.val < u.val) (u : Fin n) (r : Nat) (hr : 8 * n + 4 * u.val + 12 < r) :
    f09UpperHit cfg (some u) r = f09UpperHit cfg (cfg.kNext u) r := by
  have huLt := u.isLt; dsimp only [f09UpperHit, upperFromAux]
  rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; simp only [Bool.false_or]
  exact upperFromAux_fuel_ge_kUp hkUp n (n + 1) (cfg.kNext u) r
    (by cases hkn : cfg.kNext u with
        | none => exact ⟨by omega, by omega⟩
        | some v => have := hkUp u v hkn; have := v.isLt; exact ⟨by omega, by omega⟩)

/-- Helper: invariance of `upperFromAux` once fuel reaches `n - u.val + 1`. -/
theorem upperFromAux_fuel_ge {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) :
    ∀ (f1 f2 : Nat) (s : Option (Fin n)) (r : Nat),
      (match s with | none => 1 ≤ f1 ∧ 1 ≤ f2 | some u => n - u.val + 1 ≤ f1 ∧ n - u.val + 1 ≤ f2) →
      upperFromAux cfg f1 s r = upperFromAux cfg f2 s r := upperFromAux_fuel_ge_kUp (fun j u hk => (hv.kUp j u hk).1)

/-- If `start` is `none` or an active index, `upperFromAux` only returns `true` at `12*n + 10` or
at active indices `{8*n + 4*u + 9, 8*n + 4*u + 11, 8*n + 4*u + 12}`. -/
theorem upperFromAux_false_of_inactive {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) :
    ∀ (f : Nat) (s : Option (Fin n)) (j : Fin n), (∀ u : Fin n, s = some u → f09EActive cfg u = true) →
      f09EActive cfg j = false → upperFromAux cfg f s (8 * n + 4 * j.val + 12) = false
  | 0, _, _, _, _ => rfl
  | _ + 1, none, j, _, _ => by dsimp only [upperFromAux]; have hjLt := j.isLt; exact decide_eq_false (by omega)
  | f + 1, some u, j, hsAct, hjFalse => by
      have huAct := hsAct u rfl
      have hne : u.val ≠ j.val := fun heq => by
        have hfin : u = j := Fin.ext heq; subst hfin; rw [huAct] at hjFalse; cases hjFalse
      dsimp only [upperFromAux]
      rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
          Bool.false_or, Bool.false_or, Bool.false_or]
      exact upperFromAux_false_of_inactive hv f (cfg.kNext u) j (fun v hkn => (hv.kUp u v hkn).2.2) hjFalse

/-- Specialization of `upperFromAux_false_of_inactive` to `f09UpperHit`. -/
theorem f09UpperHit_false_of_inactive {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (s : Option (Fin n)) (j : Fin n)
    (hsAct : ∀ u : Fin n, s = some u → f09EActive cfg u = true) (hjFalse : f09EActive cfg j = false) :
    f09UpperHit cfg s (8 * n + 4 * j.val + 12) = false := upperFromAux_false_of_inactive hv (n + 1) s j hsAct hjFalse

/-- Decidable natural equality congruence rewriting `f09NodePrioVal n x` to a concrete bound. -/
theorem f09_decide_eq_prio {n : Nat} (r : Fin (12 * n + 11)) (x : F09Node n) (k : Nat)
    (hk : f09NodePrioVal n x = k) : decide (r.val = f09NodePrioVal n x) = decide (r.val = k) := by subst hk; rfl

/-- Step helper unfolding `pathSet` along an Even symbolic vertex when `r.val ≠ prio x`. -/
theorem f09_step_even_val {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) {x : F09Node n}
    (ho : f09NodeOwner x = false) {r : Fin (12 * n + 11)} (hne : r.val ≠ f09NodePrioVal n x) :
    (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)).pathSet r =
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
        (f09Encode (f09CfgEvenNode cfg x))).pathSet r := by
  rw [f09_decide_step hv (fun h => by subst h; cases ho) hne, f09CfgStepNode_even cfg ho]

/-- Step helper unfolding `pathSet` along an Odd symbolic vertex when `r.val ≠ prio x`. -/
theorem f09_step_odd_val {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) {x : F09Node n}
    (hxq : x ≠ .q) (ho : f09NodeOwner x = true) {r : Fin (12 * n + 11)} (hne : r.val ≠ f09NodePrioVal n x) :
    (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)).pathSet r =
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
        (f09Encode (f09CfgOddNode cfg x))).pathSet r := by
  rw [f09_decide_step hv hxq hne, f09CfgStepNode_odd cfg ho]

/-- Unfold `.f u → .e u → .h u` when `f09EActive cfg u = true` and `r` avoids `{f u, e u}`. -/
theorem f09_f_to_h_of_active {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (u : Fin n)
    (he : f09EActive cfg u = true) (r : Fin (12 * n + 11))
    (hrF : r.val ≠ 8 * n + 4 * u.val + 11) (hrE : r.val ≠ 4 * u.val + 4) :
    (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode (.f u))).pathSet r =
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode (.h u))).pathSet r := by
  rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; exact hrF)]; dsimp only [f09CfgOddNode]
  rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; exact hrE)]
  dsimp only [f09CfgOddNode]; rw [f09_bool_ite_true he]

/-- Unfold `.f u → .e u → .d u` when `f09EActive cfg u = false` and `r` avoids `{f u, e u}`. -/
theorem f09_f_to_d_of_inactive {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (u : Fin n)
    (heF : f09EActive cfg u = false) (r : Fin (12 * n + 11))
    (hrF : r.val ≠ 8 * n + 4 * u.val + 11) (hrE : r.val ≠ 4 * u.val + 4) :
    (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode (.f u))).pathSet r =
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode (.d u))).pathSet r := by
  rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; exact hrF)]; dsimp only [f09CfgOddNode]
  rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; exact hrE)]
  dsimp only [f09CfgOddNode]; rw [f09_bool_ite_false heF]

/-- Unfold `.g u → .f u → .e u → .h u → .k u` when `gOn u = true`, `eActive u = true`,
and `r` avoids `{g u, f u, e u, h u}`. -/
theorem f09_g_to_k_of_active {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (u : Fin n)
    (hg : cfg.gOn u = true) (he : f09EActive cfg u = true) (r : Fin (12 * n + 11))
    (hrG : r.val ≠ 4 * u.val + 6) (hrF : r.val ≠ 8 * n + 4 * u.val + 11)
    (hrE : r.val ≠ 4 * u.val + 4) (hrH : r.val ≠ 8 * n + 4 * u.val + 12) :
    (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode (.g u))).pathSet r =
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode (.k u))).pathSet r := by
  rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; exact hrG)]; dsimp only [f09CfgEvenNode]
  rw [f09_bool_ite_true hg, f09_f_to_h_of_active hv u he r hrF hrE]
  rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; exact hrH)]; rfl

/-- Any node reached from `p` or an active `g u` (`b ≤ u.val`, `b ≤ n`) has no priority in
`[8 * n + 9, 8 * n + 4 * b + 9)`, and `f09UpperHit` vanishes there as well. -/
theorem f09_upper_tail_disjoint {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) :
    ∀ (d b : Nat) (s : Option (Fin n)), b ≤ n →
      (∀ u : Fin n, s = some u → cfg.gOn u = true ∧ f09EActive cfg u = true) →
      (match s with | none => 1 ≤ d | some u => n - u.val + 1 ≤ d ∧ b ≤ u.val) →
      ∀ (r : Fin (12 * n + 11)), 8 * n + 9 ≤ r.val → r.val < 8 * n + 4 * b + 9 →
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
        (f09Encode (match s with | none => .p | some u => .g u))).pathSet r = false ∧
          f09UpperHit cfg s r.val = false := by
  intro d; obtain ⟨_, _, hqSet, _⟩ := f09Cfg_evalFun_spec hv
  induction d with
  | zero => intro b s _ _ hds _ _ _; cases s with | none => omega | some _ => dsimp at hds; omega
  | succ d ih =>
      intro b s hbn hsAct hds r hrLo hrHi; cases s with
      | none => refine ⟨?_, by dsimp [f09UpperHit, upperFromAux]; exact decide_eq_false (by omega)⟩
                rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
                exact congrFun hqSet r
      | some u =>
          dsimp only at hds; obtain ⟨hdU, hbu⟩ := hds; have huLt := u.isLt
          have hTail := ih (u.val + 1) (cfg.kNext u) (by omega)
            (fun v hkn => ⟨(hv.kUp u v hkn).2.1, (hv.kUp u v hkn).2.2⟩)
            (by cases hkn : cfg.kNext u with
                | none => omega
                | some v => have := (hv.kUp u v hkn).1; have := v.isLt; omega)
            r hrLo (by omega)
          refine ⟨?_, ?_⟩
          · rw [f09_g_to_k_of_active hv u (hsAct u rfl).1 (hsAct u rfl).2 r
                  (by omega) (by omega) (by omega) (by omega),
                f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]
            exact hTail.1
          · dsimp only [f09UpperHit, upperFromAux]
            rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
                Bool.false_or, Bool.false_or, Bool.false_or, upperFromAux_fuel_ge hv n (n + 1) (cfg.kNext u) r.val
                  (by cases hkn : cfg.kNext u with
                      | none => exact ⟨by omega, by omega⟩
                      | some v => have := (hv.kUp u v hkn).1; have := v.isLt; exact ⟨by omega, by omega⟩)]
            exact hTail.2

/-- Unfolding helper for `f09UpperHit cfg (some u) r` above `h_u`. -/
theorem f09UpperHit_step_above {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (u : Fin n) (r : Nat)
    (hr : 8 * n + 4 * u.val + 12 < r) : f09UpperHit cfg (some u) r = f09UpperHit cfg (cfg.kNext u) r :=
  f09UpperHit_step_above_kUp (fun j w hk => (hv.kUp j w hk).1) u r hr

/-- General avoidance lemma along a `kNext` tail starting from `none` (`p`) or an active `some u` (`g u`). -/
theorem f09_kChain_avoids {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) :
    ∀ (d b : Nat) (s : Option (Fin n)) (r : Fin (12 * n + 11)),
      (∀ u : Fin n, s = some u → b ≤ u.val ∧ cfg.gOn u = true ∧ f09EActive cfg u = true) →
      (match s with | none => 1 ≤ d | some u => n - u.val + 1 ≤ d) → r.val ≠ 12 * n + 10 →
      (∀ u : Fin n, b ≤ u.val → r.val ≠ 4 * u.val + 4 ∧ r.val ≠ 4 * u.val + 6 ∧
        r.val ≠ 8 * n + 4 * u.val + 9 ∧ r.val ≠ 8 * n + 4 * u.val + 11 ∧ r.val ≠ 8 * n + 4 * u.val + 12) →
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
        (f09Encode (match s with | none => .p | some u => .g u))).pathSet r = false := by
  intro d; obtain ⟨_, _, hqSet, _⟩ := f09Cfg_evalFun_spec hv
  induction d with
  | zero => intro b s _ _ hds _ _; cases s with | none => omega | some _ => dsimp at hds; omega
  | succ d ih =>
      intro b s r hsAct hds hrP hrAvoid; cases s with
      | none => rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; exact hrP)]
                exact congrFun hqSet r
      | some u =>
          dsimp only at hds; have huLt := u.isLt; have hbu := (hsAct u rfl).1; have huAv := hrAvoid u hbu
          have hTail :=
            ih b (cfg.kNext u) r (fun v hkn => by have hup := hv.kUp u v hkn; exact ⟨by omega, hup.2.1, hup.2.2⟩)
            (by cases hkn : cfg.kNext u with
                | none => omega
                | some v => have := (hv.kUp u v hkn).1; have := v.isLt; omega)
            hrP hrAvoid
          rw [f09_g_to_k_of_active hv u (hsAct u rfl).2.1 (hsAct u rfl).2.2 r huAv.2.1 huAv.2.2.2.1 huAv.1 huAv.2.2.2.2,
              f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; exact huAv.2.2.1)]
          exact hTail

/-- Exact Upper-Band `(8 * n + 9 ≤ r)` characterization for `p`, `k j`, `h j`, `g j`, `s`, `r`
under any `F09CfgValid cfg`. -/
theorem f09_upperBand_spec {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val → (val (f09Encode .p)).pathSet r = f09UpperHit cfg none r.val) ∧
    (∀ (j : Fin n) (r : Fin (12 * n + 11)), 8 * n + 4 * j.val + 12 < r.val →
      (val (f09Encode (.k j))).pathSet r = f09UpperHit cfg (cfg.kNext j) r.val) ∧
    (∀ (j : Fin n) (r : Fin (12 * n + 11)), 8 * n + 9 ≤ r.val → (val (f09Encode (.k j))).pathSet r =
        (decide (r.val = 8 * n + 4 * j.val + 9) || f09UpperHit cfg (cfg.kNext j) r.val)) ∧
    (∀ (j : Fin n) (r : Fin (12 * n + 11)), 8 * n + 9 ≤ r.val → (val (f09Encode (.h j))).pathSet r =
        (decide (r.val = 8 * n + 4 * j.val + 12) || (val (f09Encode (.k j))).pathSet r)) ∧
    (∀ (j : Fin n) (r : Fin (12 * n + 11)), f09EActive cfg j = true → 8 * n + 9 ≤ r.val →
      (val (f09Encode (.g j))).pathSet r =
        if cfg.gOn j then f09UpperHit cfg (some j) r.val else (val (f09Encode (.k j))).pathSet r) ∧
    (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (val (f09Encode .s)).pathSet r = f09UpperHit cfg cfg.sTarget r.val) ∧
    (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (val (f09Encode .r)).pathSet r = f09UpperHit cfg cfg.rTarget r.val) := by
  intro val; obtain ⟨_, _, hqSet, _⟩ := f09Cfg_evalFun_spec hv
  have hp : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (val (f09Encode .p)).pathSet r = f09UpperHit cfg none r.val := fun r _ => by
    dsimp only [val]; rw [f09Cfg_pathSet_step hv .p (by intro h; cases h) r, f09CfgStepNode_odd cfg rfl]
    dsimp only [f09CfgOddNode]; rw [congrFun hqSet r, Bool.or_false, f09_decide_eq_prio r .p (12 * n + 10) rfl]; rfl
  have hkGtAux : ∀ (d : Nat) (j : Fin n) (r : Fin (12 * n + 11)), n - j.val ≤ d →
      8 * n + 4 * j.val + 12 < r.val → (val (f09Encode (.k j))).pathSet r = f09UpperHit cfg (cfg.kNext j) r.val := by
    intro d; induction d with
    | zero => intro j _ _ _; have := j.isLt; omega
    | succ d ih =>
        intro j r hd hr; have hjLt := j.isLt; dsimp only [val]
        rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
        cases hkn : cfg.kNext j with
        | none => exact hp r (by omega)
        | some u =>
            have hup := hv.kUp j u hkn; have huLt := u.isLt
            rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
            rw [f09_bool_ite_true hup.2.1, f09Cfg_pathSet_step hv (.f u) (by intro h; cases h) r,
                f09CfgStepNode_odd cfg rfl]; dsimp only [f09CfgOddNode]
            rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
            dsimp only [f09CfgOddNode]
            rw [f09_bool_ite_true hup.2.2, f09Cfg_pathSet_step hv (.h u) (by intro h; cases h) r,
                f09CfgStepNode_odd cfg rfl]; dsimp only [f09CfgOddNode]
            rw [f09_decide_eq_prio r (.f u) (8 * n + 4 * u.val + 11) rfl,
                f09_decide_eq_prio r (.h u) (8 * n + 4 * u.val + 12) rfl]
            by_cases hhigh : 8 * n + 4 * u.val + 12 < r.val
            · have hkStepU := ih u r (by omega) hhigh; dsimp only [val] at hkStepU
              rw [decide_eq_false (by omega), decide_eq_false (by omega), Bool.false_or,
                  Bool.false_or, hkStepU, ← f09UpperHit_step_above hv u r.val hhigh]
            · have hDisj := f09_upper_tail_disjoint hv (n + 1) (u.val + 1) (cfg.kNext u) (by omega)
                (fun v hkv => ⟨(hv.kUp u v hkv).2.1, (hv.kUp u v hkv).2.2⟩)
                (by cases hkv : cfg.kNext u with
                    | none => omega | some v => have := (hv.kUp u v hkv).1; have := v.isLt; omega)
                r (by omega) (by omega)
              have hkStepU : (val (f09Encode (.k u))).pathSet r = decide (r.val = 8 * n + 4 * u.val + 9) := by
                dsimp only [val]; rw [f09Cfg_pathSet_step hv (.k u) (by intro h; cases h) r,
                  f09CfgStepNode_even cfg rfl]; dsimp only [f09CfgEvenNode]
                rw [hDisj.1, Bool.or_false, f09_decide_eq_prio r (.k u) (8 * n + 4 * u.val + 9) rfl]
              rw [hkStepU]; dsimp only [f09UpperHit, upperFromAux] at hDisj ⊢
              rw [upperFromAux_fuel_ge hv n (n + 1) (cfg.kNext u) r.val (by cases hkv : cfg.kNext u with
                    | none => exact ⟨by omega, by omega⟩
                    | some v => have := (hv.kUp u v hkv).1; have := v.isLt; exact ⟨by omega, by omega⟩),
                hDisj.2, Bool.or_false]
              cases decide (r.val = 8 * n + 4 * u.val + 11) <;> cases decide (r.val = 8 * n + 4 * u.val + 12) <;>
                cases decide (r.val = 8 * n + 4 * u.val + 9) <;> rfl
  have hkGt : ∀ (j : Fin n) (r : Fin (12 * n + 11)), 8 * n + 4 * j.val + 12 < r.val →
      (val (f09Encode (.k j))).pathSet r = f09UpperHit cfg (cfg.kNext j) r.val := fun j r hr =>
        hkGtAux n j r (by omega) hr
  have hkAll : ∀ (j : Fin n) (r : Fin (12 * n + 11)), 8 * n + 9 ≤ r.val → (val (f09Encode (.k j))).pathSet r =
      (decide (r.val = 8 * n + 4 * j.val + 9) || f09UpperHit cfg (cfg.kNext j) r.val) := fun j r hr => by
    by_cases hgt : 8 * n + 4 * j.val + 12 < r.val
    · rw [hkGt j r hgt, decide_eq_false (by omega), Bool.false_or]
    · have := j.isLt; dsimp only [val]; rw [f09Cfg_pathSet_step hv (.k j) (by intro h; cases h) r,
        f09CfgStepNode_even cfg rfl]; dsimp only [f09CfgEvenNode]
      have hDisj := f09_upper_tail_disjoint hv (n + 1) (j.val + 1) (cfg.kNext j) (by omega)
        (fun v hkv => ⟨(hv.kUp j v hkv).2.1, (hv.kUp j v hkv).2.2⟩)
        (by cases hkv : cfg.kNext j with
            | none => omega | some v => have := (hv.kUp j v hkv).1; have := v.isLt; omega) r hr (by omega)
      rw [hDisj.1, hDisj.2, f09_decide_eq_prio r (.k j) (8 * n + 4 * j.val + 9) rfl]
  have hh : ∀ (j : Fin n) (r : Fin (12 * n + 11)), 8 * n + 9 ≤ r.val → (val (f09Encode (.h j))).pathSet r =
      (decide (r.val = 8 * n + 4 * j.val + 12) || (val (f09Encode (.k j))).pathSet r) := fun j r _ => by
    dsimp only [val]; rw [f09Cfg_pathSet_step hv (.h j) (by intro h; cases h) r,
      f09CfgStepNode_odd cfg rfl, f09_decide_eq_prio r (.h j) (8 * n + 4 * j.val + 12) rfl]; rfl
  have hg : ∀ (j : Fin n) (r : Fin (12 * n + 11)), f09EActive cfg j = true → 8 * n + 9 ≤ r.val →
      (val (f09Encode (.g j))).pathSet r =
        if cfg.gOn j then f09UpperHit cfg (some j) r.val else (val (f09Encode (.k j))).pathSet r := by
    intro j r heAct hr; have := j.isLt; dsimp only [val]
    rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
    by_cases hgon : cfg.gOn j = true
    · rw [f09_bool_ite_true hgon, f09_bool_ite_true hgon,
          f09Cfg_pathSet_step hv (.f j) (by intro h; cases h) r, f09CfgStepNode_odd cfg rfl]; dsimp only [f09CfgOddNode]
      rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
      dsimp only [f09CfgOddNode]; rw [f09_bool_ite_true heAct]
      have hh' := hh j r hr; have hk' := hkAll j r hr; dsimp only [val] at hh' hk'
      rw [hh', hk', f09_decide_eq_prio r (.f j) (8 * n + 4 * j.val + 11) rfl]; dsimp only [f09UpperHit, upperFromAux]
      rw [upperFromAux_fuel_ge hv n (n + 1) (cfg.kNext j) r.val (by cases hkv : cfg.kNext j with
        | none => exact ⟨by omega, by omega⟩
        | some v => have := (hv.kUp j v hkv).1; have := v.isLt; exact ⟨by omega, by omega⟩)]
      simp only [Bool.or_left_comm, Bool.or_assoc]
    · have hgonF := Bool.eq_false_iff.mpr hgon; rw [f09_bool_ite_false hgonF, f09_bool_ite_false hgonF]
  have hs : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (val (f09Encode .s)).pathSet r = f09UpperHit cfg cfg.sTarget r.val := fun r hr => by
    dsimp only [val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
    cases hst : cfg.sTarget with
    | none => exact hp r hr
    | some m => have hact := hv.sAct m hst; have := m.isLt; have hgm := hg m r hact.2 hr
                rw [f09_bool_ite_true hact.1] at hgm; dsimp only [val] at hgm
                rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)] at hgm
                dsimp only [f09CfgEvenNode] at hgm; rw [f09_bool_ite_true hact.1] at hgm; exact hgm
  have hrFn : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (val (f09Encode .r)).pathSet r = f09UpperHit cfg cfg.rTarget r.val := fun r hr => by
    dsimp only [val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
    cases hrt : cfg.rTarget with
    | none => exact hp r hr
    | some m =>
        have hact := hv.rAct m hrt; have hgm := hg m r hact.2 hr
        rw [f09_bool_ite_true hact.1] at hgm; exact hgm
  exact ⟨hp, hkGt, hkAll, hh, hg, hs, hrFn⟩

/-- Avoidance of `[4*n + 3, 8*n + 8]` priorities (except `s` at `8*n + 6` and `r` at `8*n + 8`)
for `.p`, `.k j`, `.h j`, `.s`, `.r`. -/
theorem f09_midBand_upperReach_false {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    (∀ r : Fin (12 * n + 11), 4 * n + 3 ≤ r.val → r.val ≤ 8 * n + 8 → (val (f09Encode .p)).pathSet r = false) ∧
    (∀ (j : Fin n) (r : Fin (12 * n + 11)), 4 * n + 3 ≤ r.val → r.val ≤ 8 * n + 8 →
      (val (f09Encode (.k j))).pathSet r = false) ∧
    (∀ (j : Fin n) (r : Fin (12 * n + 11)), 4 * n + 3 ≤ r.val → r.val ≤ 8 * n + 8 →
      (val (f09Encode (.h j))).pathSet r = false) ∧ (∀ r : Fin (12 * n + 11), 4 * n + 3 ≤ r.val → r.val ≤ 8 * n + 8 →
      (val (f09Encode .s)).pathSet r = decide (r.val = 8 * n + 6)) ∧
    (∀ r : Fin (12 * n + 11), 4 * n + 3 ≤ r.val → r.val ≤ 8 * n + 8 →
      (val (f09Encode .r)).pathSet r = decide (r.val = 8 * n + 8)) := by
  intro val
  have hkMid : ∀ (j : Fin n) (r : Fin (12 * n + 11)),
      4 * n + 3 ≤ r.val → r.val ≤ 8 * n + 8 → (val (f09Encode (.k j))).pathSet r = false := fun j r hrLo hrHi => by
    have hjLt := j.isLt; dsimp only [val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]
    dsimp only [f09CfgEvenNode]; exact f09_kChain_avoids hv (n + 1) 0 (cfg.kNext j) r
      (fun v hkv => ⟨Nat.zero_le _, (hv.kUp j v hkv).2.1, (hv.kUp j v hkv).2.2⟩)
      (by cases hkv : cfg.kNext j with | none => omega | some v => have := v.isLt; omega) (by omega)
      (fun u _ => have := u.isLt; ⟨by omega, by omega, by omega, by omega, by omega⟩)
  have hpMid : ∀ r : Fin (12 * n + 11), 4 * n + 3 ≤ r.val → r.val ≤ 8 * n + 8 →
      (val (f09Encode .p)).pathSet r = false := fun r _ _ =>
    f09_kChain_avoids hv 1 0 none r (fun _ h => by cases h) (Nat.le_refl 1) (by omega)
      (fun u _ => have := u.isLt; ⟨by omega, by omega, by omega, by omega, by omega⟩)
  have hhMid : ∀ (j : Fin n) (r : Fin (12 * n + 11)), 4 * n + 3 ≤ r.val → r.val ≤ 8 * n + 8 →
      (val (f09Encode (.h j))).pathSet r = false := fun j r hrLo hrHi => by
    have hjLt := j.isLt; dsimp only [val]
    rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]; exact hkMid j r hrLo hrHi
  have hsMid : ∀ r : Fin (12 * n + 11), 4 * n + 3 ≤ r.val → r.val ≤ 8 * n + 8 →
      (val (f09Encode .s)).pathSet r = decide (r.val = 8 * n + 6) := fun r hrLo hrHi => by
    dsimp only [val]; rw [f09Cfg_pathSet_step hv .s (by intro h; cases h) r,
      f09_decide_eq_prio r .s (8 * n + 6) rfl, f09CfgStepNode_even cfg rfl]; dsimp only [f09CfgEvenNode]
    cases hst : cfg.sTarget with
    | none => rw [hpMid r hrLo hrHi, Bool.or_false]
    | some m => have hact := hv.sAct m hst; have hmLt := m.isLt
                rw [f09_f_to_h_of_active hv m hact.2 r (by omega) (by omega), hhMid m r hrLo hrHi, Bool.or_false]
  have hrMid : ∀ r : Fin (12 * n + 11), 4 * n + 3 ≤ r.val → r.val ≤ 8 * n + 8 →
      (val (f09Encode .r)).pathSet r = decide (r.val = 8 * n + 8) := fun r hrLo hrHi => by
    dsimp only [val]; rw [f09Cfg_pathSet_step hv .r (by intro h; cases h) r,
      f09_decide_eq_prio r .r (8 * n + 8) rfl, f09CfgStepNode_even cfg rfl]; dsimp only [f09CfgEvenNode]
    cases hrt : cfg.rTarget with
    | none => rw [hpMid r hrLo hrHi, Bool.or_false]
    | some m => have hact := hv.rAct m hrt; have hmLt := m.isLt
                rw [f09_g_to_k_of_active hv m hact.1 hact.2 r (by omega) (by omega) (by omega) (by omega),
                  hkMid m r hrLo hrHi, Bool.or_false]
  exact ⟨hpMid, hkMid, hhMid, hsMid, hrMid⟩

/-- Mid-band and Upper-band behavior of `.c`, `.b i`, and `.a i` when `cToS = false` and no `b_t`
goes to `.s`, showing every `.c`, `.b i`, `.a i` matches `.r` strictly above `8 * n + 4`. -/
theorem f09_bca_exitR_spec {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (hcR : cfg.cToS = false) (hbNoS : ∀ t : Fin (2 * n), cfg.bTarget t ≠ .s) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    (∀ r : Fin (12 * n + 11), 8 * n + 5 ≤ r.val → (val (f09Encode .c)).pathSet r = (val (f09Encode .r)).pathSet r) ∧
    (∀ (i : Fin (2 * n)) (r : Fin (12 * n + 11)), 8 * n + 5 ≤ r.val →
      (val (f09Encode (.b i))).pathSet r = (val (f09Encode .r)).pathSet r) ∧
    (∀ (i : Fin (2 * n)) (r : Fin (12 * n + 11)), 8 * n + 5 ≤ r.val →
      (val (f09Encode (.a i))).pathSet r = (val (f09Encode .r)).pathSet r) ∧
    (∀ (i : Fin (2 * n)) (r : Fin (12 * n + 11)), 8 * n + 9 ≤ r.val →
      (val (f09Encode (.a i))).pathSet r = f09UpperHit cfg cfg.rTarget r.val) := by
  intro val
  have hcEq : ∀ r : Fin (12 * n + 11), 8 * n + 5 ≤ r.val →
      (val (f09Encode .c)).pathSet r = (val (f09Encode .r)).pathSet r := fun r _ => by
    dsimp only [val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]
    dsimp only [f09CfgEvenNode]; rw [f09_bool_ite_false hcR]
  have hbAux : ∀ (k : Nat) (i : Fin (2 * n)) (r : Fin (12 * n + 11)), i.val ≤ k → 8 * n + 5 ≤ r.val →
      (val (f09Encode (.b i))).pathSet r = (val (f09Encode .r)).pathSet r := by
    intro k; induction k with
    | zero =>
        intro i r _ hr; have := i.isLt; dsimp only [val]
        rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
        rcases hv.bValid i with hb | hb | ⟨_, hb⟩ | ⟨_, _, _⟩
        · rw [hb]
        · exact False.elim (hbNoS i hb)
        · rw [hb]; exact hcEq r hr
        · omega
    | succ k ih =>
        intro i r _ hr; have := i.isLt; dsimp only [val]
        rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
        rcases hv.bValid i with hb | hb | ⟨_, hb⟩ | ⟨i', _, hb⟩
        · rw [hb]
        · exact False.elim (hbNoS i hb)
        · rw [hb]; exact hcEq r hr
        · rw [hb]; exact ih i' r (by omega) hr
  have hbEq : ∀ (i : Fin (2 * n)) (r : Fin (12 * n + 11)), 8 * n + 5 ≤ r.val →
      (val (f09Encode (.b i))).pathSet r = (val (f09Encode .r)).pathSet r :=
    fun i r hr => hbAux (2 * n) i r (Nat.le_of_lt i.isLt) hr
  have haEq : ∀ (i : Fin (2 * n)) (r : Fin (12 * n + 11)), 8 * n + 5 ≤ r.val →
      (val (f09Encode (.a i))).pathSet r = (val (f09Encode .r)).pathSet r := fun i r hr => by
    have := i.isLt; dsimp only [val]
    rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]; exact hbEq i r hr
  exact ⟨hcEq, hbEq, haEq, fun i r hr => (haEq i r (by omega)).trans ((f09_upperBand_spec hv).2.2.2.2.2.2 r hr)⟩

/-- Exact proof that `f09BestOdd cfg` is a valid best Odd response to `f09CfgToStrat cfg` for
every valid configuration `hv : F09CfgValid cfg`. -/
theorem f09_cfg_bestOddResponse {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) :
    IsBestOddResponse (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) := by
  refine ⟨f09Cfg_odd_valid cfg, ?_⟩
  intro v hown u hadj; let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
  obtain ⟨_, homega, _, _⟩ := f09Cfg_evalFun_spec hv; obtain ⟨_, hkGt, _, hhUp, _, hsUp, hrUp⟩ := f09_upperBand_spec hv
  rw [← f09Encode_decode v] at hown hadj ⊢; rw [← f09Encode_decode u] at hadj ⊢
  rw [f09_encode_adj] at hadj; rw [f09_encode_owner] at hown; dsimp only [f09BestOdd]; rw [f09Decode_encode]
  cases hw : f09Decode v with
  | c | s | r | b _ | d _ | g _ | k _ => rw [hw] at hown; dsimp [f09NodeOwner] at hown; cases hown
  | q | p => cases hu : f09Decode u <;> rw [hw, hu] at hadj <;> first
      | (dsimp [f09NodeAdj] at hadj; exact False.elim (Bool.false_ne_true hadj)) | exact vjLe_refl _
  | a i => cases hu : f09Decode u <;> rw [hw, hu] at hadj <;> first
      | (dsimp [f09NodeAdj] at hadj; exact False.elim (Bool.false_ne_true hadj))
      | (have : i = _ := decide_eq_true_eq.mp hadj; subst this; exact vjLe_refl _)
  | f j => cases hu : f09Decode u <;> rw [hw, hu] at hadj <;> first
      | (dsimp [f09NodeAdj] at hadj; exact False.elim (Bool.false_ne_true hadj))
      | (have : j = _ := decide_eq_true_eq.mp hadj; subst this; exact vjLe_refl _)
  | h j => cases hu : f09Decode u <;> rw [hw, hu] at hadj <;> first
      | (dsimp [f09NodeAdj] at hadj; exact False.elim (Bool.false_ne_true hadj))
      | (have : j = _ := decide_eq_true_eq.mp hadj; subst this; exact vjLe_refl _)
  | e j =>
      have hjLt := j.isLt
      have hDiff : ∀ (a b : F09Node n) (r : Fin (12 * n + 11)), (∀ r' : Fin (12 * n + 11), r.val < r'.val →
            (val (f09Encode a)).pathSet r' = (val (f09Encode b)).pathSet r') → r.val % 2 = 0 →
          (val (f09Encode a)).pathSet r = false → (val (f09Encode b)).pathSet r = true →
          vjLt (val (f09Encode a)) (val (f09Encode b)) := fun a b r hagree hpar haF hbT =>
        vjLt_of_dom_diff r.val r.isLt (by dsimp [val]; rw [homega, homega]) hagree (Or.inl ⟨hpar, haF, hbT⟩)
      have hhValAbove : ∀ r : Fin (12 * n + 11), 8 * n + 4 * j.val + 12 < r.val →
          (val (f09Encode (.h j))).pathSet r = f09UpperHit cfg (cfg.kNext j) r.val := fun r hr => by
        rw [hhUp j r (by omega), decide_eq_false (by omega), Bool.false_or, hkGt j r hr]
      have hhValAtH : (val (f09Encode (.h j))).pathSet ⟨8 * n + 4 * j.val + 12, by omega⟩ = true := by
        rw [hhUp j ⟨8 * n + 4 * j.val + 12, by omega⟩ (by dsimp; omega), decide_eq_true rfl, Bool.true_or]
      cases hu : f09Decode u with
      | d j' =>
          rw [hw, hu] at hadj; dsimp [f09NodeAdj] at hadj
          have hjEq' : j = j' := decide_eq_true_eq.mp hadj; subst hjEq'; dsimp [f09CfgOddNode]
          by_cases heAct : f09EActive cfg j = true
          · rw [f09_bool_ite_true heAct]; refine vjLe_iff_lt_or_eq.mpr (Or.inl ?_)
            cases hd : cfg.dTarget j with
            | e j'' =>
                have hjEq : j = j'' := (by
                  dsimp [f09EActive] at heAct; rw [hd] at heAct; exact decide_eq_true_eq.mp heAct : j'' = j).symm
                subst hjEq;
                refine hDiff (.h j) (.d j) ⟨4 * j.val + 4, by omega⟩ (fun r' hr' => ?_) (by dsimp; omega) ?_ ?_
                · dsimp at hr'; dsimp only [val]
                  rw [f09_step_even_val hv (x := .d j) rfl (by dsimp [f09NodePrioVal]; omega)]
                  dsimp only [f09CfgEvenNode]; rw [hd]
                  rw [f09_step_odd_val hv (x := .e j) (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
                  dsimp only [f09CfgOddNode]; rw [f09_bool_ite_true heAct]
                · dsimp only [val]
                  rw [f09_step_odd_val hv (x := .h j) (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
                  dsimp only [f09CfgOddNode];
                  rw [f09_step_even_val hv (x := .k j) rfl (by dsimp [f09NodePrioVal]; omega)]
                  dsimp only [f09CfgEvenNode]
                  exact f09_kChain_avoids hv (n + 1) (j.val + 1) (cfg.kNext j) ⟨4 * j.val + 4, by omega⟩
                    (fun v hkv => ⟨by have := (hv.kUp j v hkv).1; omega, (hv.kUp j v hkv).2.1, (hv.kUp j v hkv).2.2⟩)
                    (by cases hkv : cfg.kNext j with | none => omega | some v => have := v.isLt; omega)
                    (by dsimp; omega) (fun u _ => by dsimp only; have := u.isLt;
                                                     exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · dsimp only [val]; rw [f09_step_even_val hv (x := .d j) rfl (by dsimp [f09NodePrioVal]; omega)]
                  dsimp only [f09CfgEvenNode]; rw [hd]; exact f09_decide_hit hv (by intro h; cases h) rfl
            | s =>
                dsimp [f09EActive] at heAct; rw [hd] at heAct; cases hst : cfg.sTarget with
                | none => rw [hst] at heAct; cases heAct
                | some m =>
                    rw [hst] at heAct; have hmLt := m.isLt; obtain ⟨hjmB, hkjB⟩ := Bool.and_eq_true _ _ |>.mp heAct
                    have hjm : j.val < m.val := decide_eq_true_eq.mp hjmB
                    obtain ⟨hkjF, hkjEq⟩ := hv.eOddActiveS j m hd hst hjm (decide_eq_true_eq.mp hkjB)
                    have hdS : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
                        (val (f09Encode (.d j))).pathSet r = f09UpperHit cfg (some m) r.val := fun r hr => by
                      dsimp only [val]; rw [f09_step_even_val hv (x := .d j) rfl (by dsimp [f09NodePrioVal]; omega)]
                      dsimp only [f09CfgEvenNode]; rw [hd, hsUp r hr, hst]
                    refine hDiff (.h j) (.d j) ⟨8 * n + 4 * m.val + 12, by omega⟩ (fun r' hr' => by
                        dsimp at hr'; rw [hhValAbove r' (by omega), hdS r' (by omega),
                          f09UpperHit_step_above hv m r'.val hr', hkjEq r'.val hr'])
                      (by dsimp; omega) (by rw [hhValAbove _ (by dsimp; omega)]; exact hkjF)
                      (by rw [hdS _ (by dsimp; omega)]; dsimp [f09UpperHit, upperFromAux]; simp)
            | r | p | q | c | a _ | b _ | d _ | g _ | k _ | f _ | h _ =>
                dsimp [f09EActive] at heAct; rw [hd] at heAct; cases heAct
          · rw [f09_bool_ite_false (Bool.eq_false_iff.mpr heAct)]; exact vjLe_refl _
      | h j' =>
          rw [hw, hu] at hadj; dsimp [f09NodeAdj] at hadj
          have hjEq' : j = j' := decide_eq_true_eq.mp hadj; subst hjEq'; dsimp [f09CfgOddNode]
          by_cases heAct : f09EActive cfg j = true
          · rw [f09_bool_ite_true heAct]; exact vjLe_refl _
          · have heActF := Bool.eq_false_iff.mpr heAct; rw [f09_bool_ite_false heActF]
            refine vjLe_iff_lt_or_eq.mpr (Or.inl ?_)
            have hCmp : ∀ (tgt : Option (Fin n)), (∀ m, tgt = some m → f09EActive cfg m = true) →
                (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
                  (val (f09Encode (.d j))).pathSet r = f09UpperHit cfg tgt r.val) →
                (∀ r : Nat, 8 * n + 4 * j.val + 12 < r → f09UpperHit cfg tgt r = f09UpperHit cfg (cfg.kNext j) r) →
                vjLt (val (f09Encode (.d j))) (val (f09Encode (.h j))) := fun tgt htAct hdT htEq =>
              hDiff (.d j) (.h j) ⟨8 * n + 4 * j.val + 12, by omega⟩
                (fun r' hr' => by dsimp at hr'; rw [hdT r' (by omega), hhValAbove r' hr', htEq r'.val hr'])
                (by dsimp; omega) (by rw [hdT _ (by dsimp;
                                                    omega)]; exact f09UpperHit_false_of_inactive hv tgt j htAct heActF)
                hhValAtH
            have hdStep : ∀ (r : Fin (12 * n + 11)) (y : F09Node n), 8 * n + 9 ≤ r.val → cfg.dTarget j = y →
                (val (f09Encode (.d j))).pathSet r = (val (f09Encode y)).pathSet r := fun r y hr hy => by
              dsimp only [val]; rw [f09_step_even_val hv (x := .d j) rfl (by dsimp [f09NodePrioVal]; omega)]
              dsimp only [f09CfgEvenNode]; rw [hy]
            rcases hv.dValid j with hd | hd | hd | ⟨i, _, hd⟩
            · exact hCmp cfg.sTarget (fun m hm => (hv.sAct m hm).2)
                (fun r hr => (hdStep r .s hr hd).trans (hsUp r hr)) (hv.eOddMatchS j heActF hd)
            · exact hCmp cfg.rTarget (fun m hm => (hv.rAct m hm).2)
                (fun r hr => (hdStep r .r hr hd).trans (hrUp r hr)) (hv.eOddMatchR j heActF (by rw [hd]; intro h;
                                                                                                cases h))
            · exfalso; exact heAct (by dsimp [f09EActive]; rw [hd]; exact decide_eq_true rfl)
            · obtain ⟨hcR, hbNoS⟩ := hv.aExitR j i hd; exact hCmp cfg.rTarget (fun m hm => (hv.rAct m hm).2)
                (fun r hr => (hdStep r (.a i) hr hd).trans ((f09_bca_exitR_spec hv hcR hbNoS).2.2.2 i r hr))
                (hv.eOddMatchR j heActF (by rw [hd]; intro h; cases h))
      | q | c | s | r | p | a _ | b _ | e _ | g _ | k _ | f _ =>
          rw [hw, hu] at hadj; dsimp [f09NodeAdj] at hadj; cases hadj

/-! ## Section 4: Binary-Counter Trajectory, Prefix Cuts, & Validity Invariants -/

/-- Structural bit-search helper finding the least `j` with `lo ≤ j < n` and `f09Bit B j = true`,
bounded by step budget `fuel`. -/
def findBitFromAux (n B : Nat) : Nat → Nat → Option (Fin n)
  | 0, _ => none
  | fuel + 1, lo =>
    if h : lo < n then (if f09Bit B lo then some ⟨lo, h⟩ else findBitFromAux n B fuel (lo + 1)) else none

/-- Least set bit `j < n` of `B`, or `none` if all bits `< n` are `0`. -/
def f09FirstOne (n B : Nat) : Option (Fin n) := findBitFromAux n B n 0

/-- Least set bit `u < n` strictly above `j`, or `none` if none exists. -/
def f09NextOne (n B : Nat) (j : Fin n) : Option (Fin n) := findBitFromAux n B (n - (j.val + 1)) (j.val + 1)

/-- Fuel invariance of `findBitFromAux` once `n - lo ≤ fuel`. -/
theorem findBitFromAux_fuel_ge (n B : Nat) :
    ∀ (f1 f2 lo : Nat), n - lo ≤ f1 → n - lo ≤ f2 → findBitFromAux n B f1 lo = findBitFromAux n B f2 lo
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, lo, h1, _ => by
      have hge : ¬ (lo < n) := by omega
      dsimp only [findBitFromAux]; rw [dite_eq_right_of_eq_false (eq_false hge)]
  | _ + 1, 0, lo, _, h2 => by
      have hge : ¬ (lo < n) := by omega
      dsimp only [findBitFromAux]; rw [dite_eq_right_of_eq_false (eq_false hge)]
  | f1 + 1, f2 + 1, lo, _, _ => by
      dsimp only [findBitFromAux]; by_cases hlt : lo < n
      · rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]
        by_cases hb : f09Bit B lo = true
        · rw [f09_bool_ite_true hb, f09_bool_ite_true hb]
        · have hbF := Bool.eq_false_iff.mpr hb; rw [f09_bool_ite_false hbF, f09_bool_ite_false hbF]
          exact findBitFromAux_fuel_ge n B f1 f2 (lo + 1) (by omega) (by omega)
      · rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false hlt)]

/-- One-step unfolding of `findBitFromAux` when `lo < n` and `1 ≤ fuel`. -/
theorem findBitFromAux_step (n B fuel lo : Nat) (hlo : lo < n) (hf : 1 ≤ fuel) :
    findBitFromAux n B fuel lo = if f09Bit B lo then some ⟨lo, hlo⟩ else findBitFromAux n B (fuel - 1) (lo + 1) := by
  cases fuel with | zero => omega | succ _ => exact dite_eq_left_of_eq_true (eq_true hlo)

/-- Exact characterization of `findBitFromAux` returning `some u`. -/
theorem findBitFromAux_some (n B : Nat) : ∀ (fuel lo : Nat) (u : Fin n), findBitFromAux n B fuel lo = some u →
      lo ≤ u.val ∧ f09Bit B u.val = true ∧ ∀ w : Nat, lo ≤ w → w < u.val → f09Bit B w = false
  | 0, _, _, h => by cases h
  | fuel + 1, lo, u, h => by
      dsimp [findBitFromAux] at h; by_cases hlt : lo < n
      · rw [dite_eq_left_of_eq_true (eq_true hlt)] at h; by_cases hb : f09Bit B lo = true
        · rw [f09_bool_ite_true hb] at h; have := Option.some.inj h; subst this
          exact ⟨Nat.le_refl _, hb, fun _ _ h2 => False.elim (by dsimp at h2; omega)⟩
        · have hbF := Bool.eq_false_iff.mpr hb; rw [f09_bool_ite_false hbF] at h
          obtain ⟨h1, h2, h3⟩ := findBitFromAux_some n B fuel (lo + 1) u h
          refine ⟨by omega, h2, fun w hw1 hw2 => ?_⟩
          by_cases hw : w = lo; exact hw ▸ hbF; exact h3 w (by omega) hw2
      · rw [dite_eq_right_of_eq_false (eq_false hlt)] at h; cases h

/-- Exact characterization of `findBitFromAux` returning `none` when `n - lo ≤ fuel`. -/
theorem findBitFromAux_none (n B : Nat) :
    ∀ (fuel lo : Nat), n - lo ≤ fuel → findBitFromAux n B fuel lo = none → ∀ w : Nat, lo ≤ w → w < n →
      f09Bit B w = false
  | 0, lo, hf, _, w, hw1, hw2 => by omega
  | fuel + 1, lo, hf, h, w, hw1, hw2 => by
      have hlt : lo < n := by omega
      dsimp [findBitFromAux] at h; rw [dite_eq_left_of_eq_true (eq_true hlt)] at h; by_cases hb : f09Bit B lo = true
      · rw [f09_bool_ite_true hb] at h; cases h
      · have hbF := Bool.eq_false_iff.mpr hb; rw [f09_bool_ite_false hbF] at h; by_cases hw : w = lo
        · subst hw; exact hbF
        · exact findBitFromAux_none n B fuel (lo + 1) (by omega) h w (by omega) hw2

/-- Constructive characterization showing `findBitFromAux` equals `some u` when `u` is the
first bit `≥ lo` set in `B` and `n - lo ≤ fuel`. -/
theorem findBitFromAux_eq_some_of (n B : Nat) :
    ∀ (fuel lo : Nat) (u : Fin n), n - lo ≤ fuel → lo ≤ u.val → f09Bit B u.val = true →
      (∀ w : Nat, lo ≤ w → w < u.val → f09Bit B w = false) → findBitFromAux n B fuel lo = some u
  | 0, _, u, _, _, _, _ => by have := u.isLt; omega
  | fuel + 1, lo, u, _, hlo, hu, hzero => by
      have hlt : lo < n := Nat.lt_of_le_of_lt hlo u.isLt; dsimp [findBitFromAux]
      rw [dite_eq_left_of_eq_true (eq_true hlt)]; by_cases heq : lo = u.val
      · subst heq; rw [f09_bool_ite_true hu]
      · rw [f09_bool_ite_false (hzero lo (Nat.le_refl _) (by omega))]
        exact findBitFromAux_eq_some_of n B fuel (lo + 1) u (by omega) (by omega) hu (fun w hw1 hw2 =>
            hzero w (by omega) hw2)

/-- Constructive characterization showing `findBitFromAux` equals `none` when all bits in `[lo, n)` are `false`. -/
theorem findBitFromAux_eq_none_of (n B : Nat) :
    ∀ (fuel lo : Nat), (∀ w : Nat, lo ≤ w → w < n → f09Bit B w = false) → findBitFromAux n B fuel lo = none
  | 0, _, _ => rfl
  | fuel + 1, lo, hzero => by
      dsimp [findBitFromAux]; by_cases hlt : lo < n
      · rw [dite_eq_left_of_eq_true (eq_true hlt), f09_bool_ite_false (hzero lo (Nat.le_refl _) hlt)]
        exact findBitFromAux_eq_none_of n B fuel (lo + 1) (fun w hw1 hw2 => hzero w (by omega) hw2)
      · rw [dite_eq_right_of_eq_false (eq_false hlt)]

/-- Congruence of `findBitFromAux` when two bitmasks agree on `[lo, n)`. -/
theorem findBitFromAux_congr (n B1 B2 : Nat) :
    ∀ (fuel lo : Nat), (∀ w : Nat, lo ≤ w → w < n → f09Bit B1 w = f09Bit B2 w) →
      findBitFromAux n B1 fuel lo = findBitFromAux n B2 fuel lo
  | 0, _, _ => rfl
  | fuel + 1, lo, hagree => by
      dsimp [findBitFromAux]; by_cases hlt : lo < n
      · rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt), hagree lo (Nat.le_refl _) hlt]
        cases f09Bit B2 lo
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact findBitFromAux_congr n B1 B2 fuel (lo + 1) (fun w hw1 hw2 => hagree w (by omega) hw2)
        · simp only [↓reduceIte]
      · rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false hlt)]

/-- Helper: every bit of `0` is `false`. -/
theorem f09Bit_zero (j : Nat) : f09Bit 0 j = false := by simp [f09Bit]
/-- Helper: bit `0` of `2 * k` is `false`. -/
theorem f09Bit_double_zero (k : Nat) : f09Bit (2 * k) 0 = false := by simp [f09Bit]
/-- Helper: bit `0` of `2 * k + 1` is `true`. -/
theorem f09Bit_double_succ_zero (k : Nat) : f09Bit (2 * k + 1) 0 = true := by simp [f09Bit]
/-- Helper: bit `j + 1` of `2 * k` equals bit `j` of `k`. -/
theorem f09Bit_double_succ (k j : Nat) : f09Bit (2 * k) (j + 1) = f09Bit k j := by
  dsimp [f09Bit]; rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, show 2 * k / 2 = k by omega]
/-- Helper: bit `j + 1` of `2 * k + 1` equals bit `j` of `k`. -/
theorem f09Bit_double_one_succ (k j : Nat) : f09Bit (2 * k + 1) (j + 1) = f09Bit k j := by
  dsimp [f09Bit]; rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, show (2 * k + 1) / 2 = k by omega]

/-- When `B < 2^n - 1`, its trailing-ones count satisfies `f09TrailingOnes B < n`. -/
theorem f09TrailingOnes_lt_of_lt_pow_sub_one : ∀ (B n : Nat), B < 2 ^ n - 1 → f09TrailingOnes B < n := by
  intro B; induction B using Nat.strongRecOn with
  | ind B ih =>
      intro n hB; have hn : 1 ≤ n := by cases n with | zero => simp at hB | succ _ => omega
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩; by_cases hev : B % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k := ⟨B / 2, by omega⟩; rw [f09TrailingOnes_even k]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k + 1 := ⟨B / 2, by omega⟩
        rw [f09TrailingOnes_odd k]; have hk : k < 2 ^ n' - 1 := by rw [Nat.pow_succ'] at hB; omega
        have := ih k (by omega) n' hk; omega

/-- Exact bit specification of `B + 1` relative to `B` and `m = f09TrailingOnes B`. -/
theorem f09Bit_succ_spec : ∀ (B j : Nat), (j < f09TrailingOnes B → f09Bit (B + 1) j = false) ∧
      (j = f09TrailingOnes B → f09Bit (B + 1) j = true) ∧ (f09TrailingOnes B < j → f09Bit (B + 1) j = f09Bit B j) := by
  intro B; induction B using Nat.strongRecOn with
  | ind B ih =>
      intro j; by_cases hev : B % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k := ⟨B / 2, by omega⟩; rw [f09TrailingOnes_even k]
        refine ⟨fun h => by omega, fun hj => by subst hj; exact f09Bit_double_succ_zero k, fun hj => ?_⟩
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩; rw [f09Bit_double_one_succ, f09Bit_double_succ]
      · obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k + 1 := ⟨B / 2, by omega⟩
        rw [f09TrailingOnes_odd k, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]; cases j with
        | zero => exact ⟨fun _ => f09Bit_double_zero (k + 1), fun h => by omega, fun h => by omega⟩
        | succ j' => rw [f09Bit_double_succ, f09Bit_double_one_succ]; obtain ⟨h1, h2', h3⟩ := ih k (by omega) j'
                     exact ⟨fun h => h1 (by omega), fun h => h2' (by omega), fun h => h3 (by omega)⟩

/-- For `B < 2^n - 1`, `f09FirstOne n (B + 1)` points to `f09TrailingOnes B`. -/
theorem f09FirstOne_succ (n B : Nat) (hB : B < 2 ^ n - 1) :
    f09FirstOne n (B + 1) = some ⟨f09TrailingOnes B, f09TrailingOnes_lt_of_lt_pow_sub_one B n hB⟩ :=
  findBitFromAux_eq_some_of n (B + 1) n 0 _ (Nat.le_refl _) (Nat.zero_le _)
    ((f09Bit_succ_spec B _).2.1 rfl) (fun w _ hw => (f09Bit_succ_spec B w).1 hw)

/-- For `B < 2^n - 1` and `j < f09TrailingOnes B`, `f09NextOne n (B + 1) j` equals `some m`. -/
theorem f09NextOne_succ_of_lt (n B : Nat) (hB : B < 2 ^ n - 1) (j : Fin n) (hj : j.val < f09TrailingOnes B) :
    f09NextOne n (B + 1) j = some ⟨f09TrailingOnes B, f09TrailingOnes_lt_of_lt_pow_sub_one B n hB⟩ :=
  findBitFromAux_eq_some_of n (B + 1) (n - (j.val + 1)) (j.val + 1) _ (Nat.le_refl _) hj
    ((f09Bit_succ_spec B _).2.1 rfl) (fun w _ hw => (f09Bit_succ_spec B w).1 hw)

/-- For `f09TrailingOnes B ≤ j.val`, `f09NextOne n (B + 1) j = f09NextOne n B j`. -/
theorem f09NextOne_succ_of_ge (n B : Nat) (j : Fin n) (hj : f09TrailingOnes B ≤ j.val) :
    f09NextOne n (B + 1) j = f09NextOne n B j :=
  findBitFromAux_congr n (B + 1) B (n - (j.val + 1)) (j.val + 1) (fun w hw _ => (f09Bit_succ_spec B w).2.2 (by omega))

/-- `f09NextOne n B j = some u` forces `j.val < u.val` and `f09Bit B u.val = true`. -/
theorem f09NextOne_spec {n B : Nat} {j u : Fin n} (h : f09NextOne n B j = some u) :
    j.val < u.val ∧ f09Bit B u.val = true ∧ ∀ w : Nat, j.val < w → w < u.val → f09Bit B w = false :=
  let ⟨h1, h2, h3⟩ := findBitFromAux_some n B (n - (j.val + 1)) (j.val + 1) u h;
  ⟨by omega, h2, fun w hw1 hw2 => h3 w (by omega) hw2⟩

/-- `f09FirstOne n B = some u` gives `f09Bit B u.val = true` and `0 .. u-1` false. -/
theorem f09FirstOne_spec {n B : Nat} {u : Fin n} (h : f09FirstOne n B = some u) :
    f09Bit B u.val = true ∧ ∀ w : Nat, w < u.val → f09Bit B w = false :=
  let ⟨_, h2, h3⟩ := findBitFromAux_some n B n 0 u h; ⟨h2, fun w hw => h3 w (Nat.zero_le _) hw⟩

/-- At `B = 0`, `f09FirstOne n 0 = none`. -/
theorem f09FirstOne_zero (n : Nat) : f09FirstOne n 0 = none :=
  findBitFromAux_eq_none_of n 0 n 0 (fun w _ _ => f09Bit_zero w)

/-- At `B = 0`, `f09NextOne n 0 j = none`. -/
theorem f09NextOne_zero (n : Nat) (j : Fin n) : f09NextOne n 0 j = none :=
  findBitFromAux_eq_none_of n 0 (n - (j.val + 1)) (j.val + 1) (fun w _ _ => f09Bit_zero w)

/-- At `B = 2^n - 1` (`1 ≤ n`), `f09FirstOne n (2^n - 1) = some ⟨0, hn⟩`. -/
theorem f09FirstOne_all_ones (n : Nat) (hn : 1 ≤ n) : f09FirstOne n (2 ^ n - 1) = some ⟨0, hn⟩ := by
  have hbit : f09Bit (2 ^ n - 1) 0 = true := by
    have := (f09Bit_lt_trailingOnes (2 ^ n - 1) (2 ^ n - 1) 0 (Nat.le_refl _)).1;
    rw [f09TrailingOnes_pow_sub_one] at this; exact this hn
  exact findBitFromAux_eq_some_of n (2 ^ n - 1) n 0 ⟨0, hn⟩ (Nat.le_refl _) (Nat.zero_le _) hbit
    (fun _ _ hw => False.elim (by dsimp at hw; omega))

/-- At `B = 2^n - 1`, `f09NextOne n (2^n - 1) j` moves to `j + 1` or `none`. -/
theorem f09NextOne_all_ones (n : Nat) (j : Fin n) :
    f09NextOne n (2 ^ n - 1) j = if h : j.val + 1 < n then some ⟨j.val + 1, h⟩ else none := by
  by_cases h : j.val + 1 < n
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have hbit : f09Bit (2 ^ n - 1) (j.val + 1) = true := by
      have := (f09Bit_lt_trailingOnes (2 ^ n - 1) (2 ^ n - 1) (j.val + 1) (Nat.le_refl _)).1
      rw [f09TrailingOnes_pow_sub_one] at this; exact this h
    exact findBitFromAux_eq_some_of n (2 ^ n - 1) (n - (j.val + 1)) (j.val + 1)
      ⟨j.val + 1, h⟩ (Nat.le_refl _) (Nat.le_refl _) hbit (fun _ _ hw2 => False.elim (by dsimp at hw2; omega))
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact findBitFromAux_eq_none_of n (2 ^ n - 1) (n - (j.val + 1)) (j.val + 1) (fun _ _ _ => False.elim (by omega))

/-- Any node reached from `none` or `some u` (`b ≤ u.val`, `b ≤ n`) has `upperFromAux = false`
for every priority `r < 8 * n + 4 * b + 9`. -/
theorem upperFromAux_gt_false {n : Nat} {cfg : F09Cfg n} (hkUp : ∀ j u : Fin n, cfg.kNext j = some u → j.val < u.val) :
    ∀ (f b : Nat) (s : Option (Fin n)) (r : Nat),
      b ≤ n → (∀ u : Fin n, s = some u → b ≤ u.val) → r < 8 * n + 4 * b + 9 → upperFromAux cfg f s r = false
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, none, r, _, _, hr => by dsimp only [upperFromAux]; exact decide_eq_false (by omega)
  | f + 1, b, some u, r, _, hbu, hr => by
      have hb := hbu u rfl; dsimp only [upperFromAux]
      rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega), Bool.false_or,
          Bool.false_or, Bool.false_or]
      exact upperFromAux_gt_false hkUp f (u.val + 1) (cfg.kNext u) r u.isLt (fun v hkn => by have := hkUp u v hkn;
                                                                                             omega) (by omega)

/-- Specialization of `upperFromAux_gt_false` to `f09UpperHit`. -/
theorem f09UpperHit_lt_false {n : Nat} {cfg : F09Cfg n} (hkUp : ∀ j u : Fin n, cfg.kNext j = some u → j.val < u.val)
    (b : Nat) (hbn : b ≤ n) (s : Option (Fin n)) (r : Nat) (hbu : ∀ u : Fin n, s = some u → b ≤ u.val)
    (hr : r < 8 * n + 4 * b + 9) : f09UpperHit cfg s r = false := upperFromAux_gt_false hkUp (n + 1) b s r hbn hbu hr

/-- Upper-band agreement along `findBitFromAux` from `lo₁` to `lo₂` (`≤ u + 1`) for all
`8 * n + 4 * u + 9 ≤ r` when `f09Bit B u = false`. -/
theorem f09UpperHit_findBitFrom_ge9 {n : Nat} {cfg : F09Cfg n}
    (hkUp : ∀ j u : Fin n, cfg.kNext j = some u → j.val < u.val) (B lo₀ : Nat)
    (hkB : ∀ u : Fin n, lo₀ ≤ u.val → f09Bit B u.val = true → cfg.kNext u = f09NextOne n B u)
    (u : Fin n) (huF : f09Bit B u.val = false) (r : Nat) (hr : 8 * n + 4 * u.val + 9 ≤ r) :
    ∀ (d lo₁ lo₂ : Nat), d = lo₂ - lo₁ → lo₀ ≤ lo₁ → lo₁ ≤ lo₂ → lo₂ ≤ u.val + 1 →
      f09UpperHit cfg (findBitFromAux n B (n - lo₁) lo₁) r = f09UpperHit cfg (findBitFromAux n B (n - lo₂) lo₂) r := by
  intro d; induction d with
  | zero => intro lo₁ lo₂ _ _ _ _; have heq : lo₁ = lo₂ := by omega
            subst heq; rfl
  | succ _ ih =>
      intro lo₁ lo₂ _ h0 _ _; have hloN : lo₁ < n := Nat.lt_of_lt_of_le (by omega) u.isLt
      rw [findBitFromAux_step n B (n - lo₁) lo₁ hloN (by omega)]; by_cases hb : f09Bit B lo₁ = true
      · have hne : lo₁ ≠ u.val := fun heq => by subst heq; rw [hb] at huF; cases huF
        rw [f09_bool_ite_true hb, f09UpperHit_step_above_kUp hkUp ⟨lo₁, hloN⟩ r (by dsimp; omega),
            hkB ⟨lo₁, hloN⟩ (by dsimp; exact h0) (by dsimp; exact hb)]
        exact ih (lo₁ + 1) lo₂ (by omega) (by omega) (by omega) (by omega)
      · rw [f09_bool_ite_false (Bool.eq_false_iff.mpr hb)]
        exact ih (lo₁ + 1) lo₂ (by omega) (by omega) (by omega) (by omega)

/-- Upper-band agreement along `findBitFromAux` strictly above `8 * n + 4 * j + 12`. -/
theorem f09UpperHit_findBitFrom_eq {n : Nat} {cfg : F09Cfg n}
    (hkUp : ∀ j u : Fin n, cfg.kNext j = some u → j.val < u.val) (B lo₀ : Nat)
    (hkB : ∀ u : Fin n, lo₀ ≤ u.val → f09Bit B u.val = true → cfg.kNext u = f09NextOne n B u)
    (j : Fin n) (hjF : f09Bit B j.val = false) (r : Nat) (hr : 8 * n + 4 * j.val + 12 < r) :
    ∀ (d lo₁ lo₂ : Nat), d = lo₂ - lo₁ → lo₀ ≤ lo₁ → lo₁ ≤ lo₂ → lo₂ ≤ j.val + 1 →
      f09UpperHit cfg (findBitFromAux n B (n - lo₁) lo₁) r = f09UpperHit cfg (findBitFromAux n B (n - lo₂) lo₂) r :=
  f09UpperHit_findBitFrom_ge9 hkUp B lo₀ hkB j hjF r (by omega)

/-- Prefix-walk equivalence to `f09NextOne n B m` across `1`-bits `k ∈ [lo₀, m]` when `f09Bit B m = false`
and `8 * n + 4 * m + 8 < r` (covering both `8 * n + 4 * m + 12` and all larger priorities). -/
theorem f09UpperHit_run_to_m {n : Nat} {cfg : F09Cfg n}
    (hkUp : ∀ j u : Fin n, cfg.kNext j = some u → j.val < u.val) (B lo₀ : Nat) (m : Fin n)
    (hmF : f09Bit B m.val = false) (hbits : ∀ u : Nat, lo₀ ≤ u → u < m.val → f09Bit B u = true)
    (hkB : ∀ u : Fin n, lo₀ ≤ u.val → u.val < m.val → cfg.kNext u = f09NextOne n B u)
    (r : Nat) (hr : 8 * n + 4 * m.val + 8 < r) : ∀ (d k : Nat), d = m.val - k → lo₀ ≤ k → k ≤ m.val →
      f09UpperHit cfg (findBitFromAux n B (n - k) k) r = f09UpperHit cfg (f09NextOne n B m) r := by
  intro d; induction d with
  | zero => intro k _ _ _; have heq : k = m.val := by omega
            subst heq; rw [findBitFromAux_step n B (n - m.val) m.val m.isLt (by omega), f09_bool_ite_false hmF]; rfl
  | succ d ih =>
      intro k _ hk0 _; have hltM : k < m.val := by omega
      have hkN : k < n := Nat.lt_trans hltM m.isLt
      rw [findBitFromAux_step n B (n - k) k hkN (by omega), f09_bool_ite_true (hbits k hk0 hltM),
          f09UpperHit_step_above_kUp hkUp ⟨k, hkN⟩ r (by dsimp; omega),
            hkB ⟨k, hkN⟩ (by dsimp; exact hk0) (by dsimp; exact hltM)]
      exact ih (k + 1) (by omega) (by omega) (by omega)

/-- Symbolic phase tags indexing every `switch_all` iteration in Friedmann's binary-counter run. -/
inductive F09StepTag (n : Nat) : Type where
  | init : F09StepTag n
  | walk : (B k : Nat) → F09StepTag n
  | collectS : (B : Nat) → F09StepTag n
  | resetR : (B : Nat) → F09StepTag n
  | finalWalk : (k : Nat) → F09StepTag n

/-- Well-formedness predicate on `F09StepTag n`. -/
def F09TagValid (n : Nat) : F09StepTag n → Prop
  | .init => 1 ≤ n
  | .collectS B | .resetR B => 1 ≤ n ∧ B < 2 ^ n - 1
  | .walk B k => 1 ≤ n ∧ B < 2 ^ n - 1 ∧ k ≤ 2 * f09TrailingOnes B + 4
  | .finalWalk k => 1 ≤ n ∧ k ≤ 2 * n

/-- Predecessor vertex of `b i`: `.c` when `i = 0`, else `.b (i - 1)`. -/
def f09BPred {n : Nat} (i : Fin (2 * n)) : F09Node n :=
  if h0 : i.val = 0 then .c else .b ⟨i.val - 1, by omega⟩

/-- Closed-form Even strategy configuration induced by `tag : F09StepTag n`. -/
def f09CfgOfTag (n : Nat) : F09StepTag n → F09Cfg n
  | .init =>
      { gOn := fun _ => true, kNext := fun _ => none, sTarget := none, rTarget := none,
        cToS := true, bTarget := f09BPred, dTarget := fun _ => .s }
  | .walk B k =>
      let m := f09TrailingOnes B; let fo := f09FirstOne n B
      { gOn := fun j => f09Bit B j.val, kNext := fun j => f09NextOne n B j,
        sTarget := fo, rTarget := fo, cToS := false,
        bTarget := fun i => if i.val < k then f09BPred i else .r,
        dTarget := fun j =>
          if f09Bit B j.val then .e j
          else if j.val = m ∧ k = 2 * m + 4 then .e j
          else if k = 0 then .r
          else if k = 1 then .a ⟨2 * j.val + 1, by have := j.isLt; omega⟩
          else if h : k - 2 < 2 * n then .a ⟨k - 2, h⟩ else .r }
  | .collectS B =>
      let m := f09TrailingOnes B; let fo := f09FirstOne n B
      { gOn := fun j => f09Bit B j.val || decide (j.val = m),
        kNext := fun j => f09NextOne n B j,
        sTarget := if hm : m < n then some ⟨m, hm⟩ else none, rTarget := fo, cToS := false,
        bTarget := fun i => if i.val < 2 * m + 5 then f09BPred i else .r,
        dTarget := fun j =>
          if f09Bit B j.val || decide (j.val = m) then .e j
          else if h : 2 * m + 3 < 2 * n then .a ⟨2 * m + 3, h⟩ else .r }
  | .resetR B =>
      let m := f09TrailingOnes B
      { gOn := fun j => f09Bit B j.val || decide (j.val = m),
        kNext := fun j => f09NextOne n (B + 1) j, sTarget := if hm : m < n then some ⟨m, hm⟩ else none,
        rTarget := if hm : m < n then some ⟨m, hm⟩ else none,
        cToS := true, bTarget := fun _ => .s,
        dTarget := fun j => if f09Bit (B + 1) j.val then .e j else .s }
  | .finalWalk k =>
      let B := 2 ^ n - 1; let fo := f09FirstOne n B
      { gOn := fun _ => true, kNext := fun j => f09NextOne n B j, sTarget := fo, rTarget := fo,
        cToS := false, bTarget := fun i => if i.val < k then f09BPred i else .r,
        dTarget := fun j => .e j }

/-- Complete exact sequence of `9 * 2^n - 7` `switch_all` tags from `.init` to `.finalWalk (2 * n)`. -/
def f09TagList (n : Nat) : List (F09StepTag n) :=
  [.init] ++
    ((List.range (2 ^ n - 1)).flatMap fun B =>
      ((List.range (2 * f09TrailingOnes B + 5)).map (fun k => F09StepTag.walk B k)) ++
        [F09StepTag.collectS B, F09StepTag.resetR B]) ++
    ((List.range (2 * n + 1)).map F09StepTag.finalWalk)

/-- Helper summing lengths of mapped sublists inside a `flatMap`. -/
theorem list_length_flatMap_sum {α β : Type _} (f : α → List β) :
    ∀ xs : List α, (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum
  | [] => rfl
  | _ :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      rw [list_length_flatMap_sum f xs]

/-- Exact length formula `(f09TagList n).length = 9 * 2 ^ n - 7` for `1 ≤ n`. -/
theorem f09TagList_length (n : Nat) (hn : 1 ≤ n) : (f09TagList n).length = 9 * 2 ^ n - 7 := by
  have hpow : 2 ≤ 2 ^ n := by induction hn with | refl => decide | step _ ih => rw [Nat.pow_succ]; omega
  dsimp only [f09TagList]
  rw [List.length_append, List.length_append, List.length_singleton, List.length_map,
      List.length_range, list_length_flatMap_sum]
  have hmap :
      ((List.range (2 ^ n - 1)).map (fun B =>
        (((List.range (2 * f09TrailingOnes B + 5)).map
          (fun k => (F09StepTag.walk B k : F09StepTag n))) ++
          [(F09StepTag.collectS B : F09StepTag n), .resetR B]).length)).sum = phaseLenSum n := by
    dsimp only [phaseLenSum]; congr 1; apply List.map_congr_left; intro B _
    rw [List.length_append, List.length_map, List.length_range]; dsimp [List.length]
  rw [hmap]; have := friedmann09_total_steps_formula n hn; omega

/-- Ascending priority index (`0 .. 5 * n + 2`) of Even nodes in `friedmann09Game n`. -/
def f09EvenIdx (n : Nat) : F09Node n → Nat
  | .d j => 2 * j.val
  | .g j => 2 * j.val + 1
  | .b i => 2 * n + i.val
  | .c => 4 * n
  | .s => 4 * n + 1
  | .r => 4 * n + 2
  | .k j => 4 * n + 3 + j.val
  | _ => 5 * n + 3

/-- Prefix hybrid `F09Cfg n` taking `cfg₂` at Even indices `< cut` and `cfg₁` at indices `≥ cut`. -/
def f09PrefixCfg {n : Nat} (cfg₁ cfg₂ : F09Cfg n) (cut : Nat) : F09Cfg n where
  gOn j := if 2 * j.val + 1 < cut then cfg₂.gOn j else cfg₁.gOn j
  kNext j := if 4 * n + 3 + j.val < cut then cfg₂.kNext j else cfg₁.kNext j
  sTarget := if 4 * n + 1 < cut then cfg₂.sTarget else cfg₁.sTarget
  rTarget := if 4 * n + 2 < cut then cfg₂.rTarget else cfg₁.rTarget
  cToS := if 4 * n < cut then cfg₂.cToS else cfg₁.cToS
  bTarget i := if 2 * n + i.val < cut then cfg₂.bTarget i else cfg₁.bTarget i
  dTarget j := if 2 * j.val < cut then cfg₂.dTarget j else cfg₁.dTarget j

/-- `f09PrefixCfg cfg₁ cfg₂ 0` equals `cfg₁`. -/
theorem f09PrefixCfg_zero {n : Nat} (cfg₁ cfg₂ : F09Cfg n) : f09PrefixCfg cfg₁ cfg₂ 0 = cfg₁ := by
  cases cfg₁; cases cfg₂; rfl

/-- `f09PrefixCfg cfg₁ cfg₂ (5 * n + 3)` equals `cfg₂`. -/
theorem f09PrefixCfg_full {n : Nat} (cfg₁ cfg₂ : F09Cfg n) : f09PrefixCfg cfg₁ cfg₂ (5 * n + 3) = cfg₂ := by
  cases cfg₁; cases cfg₂; dsimp only [f09PrefixCfg]; congr 1 <;>
    first | (funext x; exact f09_ite_pos (by have := x.isLt; omega) _ _)
          | exact f09_ite_pos (by omega) _ _

/-- Unfolding `f09BPred i = .c` when `i.val = 0`. -/
theorem f09BPred_zero {n : Nat} (i : Fin (2 * n)) (h : i.val = 0) : f09BPred i = .c :=
  dite_eq_left_of_eq_true (eq_true h)

/-- Unfolding `f09BPred i = .b ⟨i - 1, _⟩` when `i.val ≠ 0`. -/
theorem f09BPred_succ {n : Nat} (i : Fin (2 * n)) (h : i.val ≠ 0) : f09BPred i = .b ⟨i.val - 1, by omega⟩ :=
  dite_eq_right_of_eq_false (eq_false h)

/-- Strict `vjLt` comparison via highest differing even-priority bit in `pathSet`. -/
theorem f09_vjLt_even_diff {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (x y : F09Node n) (r : Fin (12 * n + 11))
    (hagree : ∀ r' : Fin (12 * n + 11), r.val < r'.val →
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)).pathSet r' =
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode y)).pathSet r')
    (hpar : r.val % 2 = 0)
    (hxF : (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)).pathSet r = false)
    (hyT : (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode y)).pathSet r = true) :
    vjLt (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x))
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode y)) :=
  let ⟨_, homega, _, _⟩ := f09Cfg_evalFun_spec hv
  vjLt_of_dom_diff r.val r.isLt (by rw [homega, homega]) hagree (Or.inl ⟨hpar, hxF, hyT⟩)

/-- Strict `vjLt` comparison via highest differing odd-priority bit in `pathSet`. -/
theorem f09_vjLt_odd_diff {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (x y : F09Node n) (r : Fin (12 * n + 11))
    (hagree : ∀ r' : Fin (12 * n + 11), r.val < r'.val →
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)).pathSet r' =
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode y)).pathSet r')
    (hpar : r.val % 2 = 1)
    (hxT : (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)).pathSet r = true)
    (hyF : (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode y)).pathSet r = false) :
    vjLt (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x))
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode y)) :=
  let ⟨_, homega, _, _⟩ := f09Cfg_evalFun_spec hv
  vjLt_of_dom_diff r.val r.isLt (by rw [homega, homega]) hagree (Or.inr ⟨hpar, hxT, hyF⟩)

/-- Upper-band value of `.d u` when `f09EActive cfg u = false`: `false` at `h_u`, and
`f09UpperHit cfg (cfg.kNext u)` strictly above `h_u`. -/
theorem f09_d_inactive_upper {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (u : Fin n) (huAF : f09EActive cfg u = false) (r : Fin (12 * n + 11)) (hr : 8 * n + 4 * u.val + 12 ≤ r.val) :
    (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode (.d u))).pathSet r =
      if 8 * n + 4 * u.val + 12 < r.val then f09UpperHit cfg (cfg.kNext u) r.val else false := by
  have huLt := u.isLt; obtain ⟨_, _, _, _, _, hsUp, hrUp⟩ := f09_upperBand_spec hv
  rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
  have hdTgt : ∀ tgt : Option (Fin n), (∀ m, tgt = some m → f09EActive cfg m = true) →
      (∀ r' : Nat, 8 * n + 4 * u.val + 12 < r' → f09UpperHit cfg tgt r' = f09UpperHit cfg (cfg.kNext u) r') →
      f09UpperHit cfg tgt r.val =
        if 8 * n + 4 * u.val + 12 < r.val then f09UpperHit cfg (cfg.kNext u) r.val else false :=
          fun tgt htAct htEq => by
    by_cases hgt : 8 * n + 4 * u.val + 12 < r.val
    · rw [f09_ite_pos hgt]; exact htEq r.val hgt
    · rw [f09_ite_neg hgt, show r.val = 8 * n + 4 * u.val + 12 by omega]
      exact f09UpperHit_false_of_inactive hv tgt u htAct huAF
  rcases hv.dValid u with hd | hd | hd | ⟨i, _, hd⟩
  · rw [hd, hsUp r (by omega)]; exact hdTgt cfg.sTarget (fun m hm => (hv.sAct m hm).2) (hv.eOddMatchS u huAF hd)
  · rw [hd, hrUp r (by omega)]
    exact hdTgt cfg.rTarget (fun m hm => (hv.rAct m hm).2) (hv.eOddMatchR u huAF (by rw [hd]; intro h; cases h))
  · exfalso; have hT : f09EActive cfg u = true := by dsimp only [f09EActive]; rw [hd]; exact decide_eq_true rfl
    rw [hT] at huAF; cases huAF
  · obtain ⟨hcR, hbNoS⟩ := hv.aExitR u i hd; rw [hd, (f09_bca_exitR_spec hv hcR hbNoS).2.2.2 i r (by omega)]
    exact hdTgt cfg.rTarget (fun m hm => (hv.rAct m hm).2) (hv.eOddMatchR u huAF (by rw [hd]; intro h; cases h))

/-- When `f09EActive cfg j = true`, `.f j` strictly beats `.k j` at `h j` (`8*n + 4*j + 12`). -/
theorem f09_g_f_gt_k {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (j : Fin n) (heAct : f09EActive cfg j = true) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    vjLt (val (f09Encode (.k j))) (val (f09Encode (.f j))) := by
  intro val; have hj := j.isLt; obtain ⟨_, _, _, hhUp, _, _, _⟩ := f09_upperBand_spec hv
  have hfEq : ∀ r : Fin (12 * n + 11), 8 * n + 4 * j.val + 12 ≤ r.val →
      (val (f09Encode (.f j))).pathSet r = (val (f09Encode (.h j))).pathSet r := fun r hr =>
    f09_f_to_h_of_active hv j heAct r (by omega) (by omega)
  have hkDisj : (val (f09Encode (.k j))).pathSet ⟨8 * n + 4 * j.val + 12, by omega⟩ = false := by
    dsimp only [val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
    exact (f09_upper_tail_disjoint hv (n + 1) (j.val + 1) (cfg.kNext j) (by omega)
      (fun v hkv => ⟨(hv.kUp j v hkv).2.1, (hv.kUp j v hkv).2.2⟩)
      (by cases hkv : cfg.kNext j with | none => omega | some v => have := (hv.kUp j v hkv).1; have := v.isLt; omega)
      ⟨8 * n + 4 * j.val + 12, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
  refine f09_vjLt_even_diff hv (.k j) (.f j) ⟨8 * n + 4 * j.val + 12, by omega⟩ (fun r' hr' => by
      dsimp at hr'; rw [hfEq r' (by omega), hhUp j r' (by omega), decide_eq_false (by omega), Bool.false_or])
    (by dsimp; omega) hkDisj ?_
  rw [hfEq _ (Nat.le_refl _), hhUp j _ (by dsimp; omega), decide_eq_true rfl, Bool.true_or]

/-- When `f09EActive cfg j = false`, `.k j` strictly beats `.f j` at `f j` (`8*n + 4*j + 11`). -/
theorem f09_g_k_gt_f {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (j : Fin n)
    (heActF : f09EActive cfg j = false) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    vjLt (val (f09Encode (.f j))) (val (f09Encode (.k j))) := by
  intro val; have hj := j.isLt; obtain ⟨_, hkGt, hkAll, _, _, _, _⟩ := f09_upperBand_spec hv
  have hkDisj : ∀ r : Fin (12 * n + 11), 8 * n + 4 * j.val + 9 < r.val → r.val ≤ 8 * n + 4 * j.val + 12 →
      (val (f09Encode (.k j))).pathSet r = false := fun r hr1 hr2 => by
    rw [hkAll j r (by omega), decide_eq_false (by omega), Bool.false_or]
    exact f09UpperHit_lt_false (fun a b h => (hv.kUp a b h).1) (j.val + 1) (by omega)
      (cfg.kNext j) r.val (fun v hkv => by have := (hv.kUp j v hkv).1; omega) (by omega)
  refine f09_vjLt_odd_diff hv (.f j) (.k j) ⟨8 * n + 4 * j.val + 11, by omega⟩ (fun r' hr' => by
      dsimp at hr';
      rw [f09_f_to_d_of_inactive hv j heActF r' (by omega) (by omega), f09_d_inactive_upper hv j heActF r' (by omega)]
      by_cases hgt : 8 * n + 4 * j.val + 12 < r'.val
      · rw [f09_ite_pos hgt, hkGt j r' hgt]
      · rw [f09_ite_neg hgt]; exact (hkDisj r' (by omega) (by omega)).symm)
    (by dsimp; omega) (f09_decide_hit hv (by intro h; cases h) rfl) (hkDisj _ (by dsimp; omega) (by dsimp; omega))

/-- When `sTarget` and `rTarget` induce identical `f09UpperHit` strictly above `8 * n + 8`,
`.r` strictly beats `.s` at `8 * n + 8`. -/
theorem f09_r_gt_s_of_upper_eq {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (heq : ∀ r : Nat, 8 * n + 8 < r → f09UpperHit cfg cfg.sTarget r = f09UpperHit cfg cfg.rTarget r) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    vjLt (val (f09Encode .s)) (val (f09Encode .r)) := by
  intro val; obtain ⟨_, _, _, _, _, hsUp, hrUp⟩ := f09_upperBand_spec hv; obtain ⟨_, _, _, hsMid, hrMid⟩ :=
    f09_midBand_upperReach_false hv
  refine f09_vjLt_even_diff hv .s .r ⟨8 * n + 8, by omega⟩
    (fun r' hr' => by dsimp at hr'; rw [hsUp r' (by omega), hrUp r' (by omega), heq r'.val hr']) (by dsimp; omega) ?_ ?_
  · rw [hsMid _ (by dsimp; omega) (by dsimp; omega)]; exact decide_eq_false (by dsimp; omega)
  · rw [hrMid _ (by dsimp; omega) (by dsimp; omega)]; exact decide_eq_true rfl

/-- When `sTarget` hits an even upper priority `r₀ > 8 * n + 8` missed by `rTarget` and agrees
strictly above `r₀`, `.s` strictly beats `.r` at `r₀`. -/
theorem f09_s_gt_r_of_hit_above {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (r₀ : Fin (12 * n + 11)) (hgt : 8 * n + 8 < r₀.val) (hpar : r₀.val % 2 = 0)
    (hsT : f09UpperHit cfg cfg.sTarget r₀.val = true) (hrF : f09UpperHit cfg cfg.rTarget r₀.val = false)
    (hagree : ∀ r' : Fin (12 * n + 11), r₀.val < r'.val →
        f09UpperHit cfg cfg.sTarget r'.val = f09UpperHit cfg cfg.rTarget r'.val) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    vjLt (val (f09Encode .r)) (val (f09Encode .s)) := by
  intro val; obtain ⟨_, _, _, _, _, hsUp, hrUp⟩ := f09_upperBand_spec hv; exact f09_vjLt_even_diff hv .r .s r₀
    (fun r' hr' => by rw [hrUp r' (by omega), hsUp r' (by omega), (hagree r' hr').symm])
    hpar (by rw [hrUp r₀ (by omega), hrF]) (by rw [hsUp r₀ (by omega), hsT])

/-- Exact valuation characterization of `.c`, `.b i`, and `.a i` when `cToS = false` and `b`
splits at threshold `K` (`f09BPred` below `K`, `.r` at or above `K`). -/
theorem f09_walkB_bca_spec {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (hcR : cfg.cToS = false) (K : Nat) (hbLt : ∀ i : Fin (2 * n), i.val < K → cfg.bTarget i = f09BPred i)
    (hbGe : ∀ i : Fin (2 * n), K ≤ i.val → cfg.bTarget i = .r) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    (∀ r : Fin (12 * n + 11), 4 * n + 3 ≤ r.val → r.val < 8 * n + 4 → (val (f09Encode .c)).pathSet r = false) ∧
    ((val (f09Encode .c)).pathSet ⟨8 * n + 4, by omega⟩ = true) ∧ (∀ (i : Fin (2 * n)), i.val < K →
      (∀ r : Fin (12 * n + 11), 8 * n + 4 ≤ r.val →
          (val (f09Encode (.b i))).pathSet r = (val (f09Encode .c)).pathSet r) ∧
      (∀ r : Fin (12 * n + 11), 4 * n + 2 * i.val + 4 ≤ r.val → r.val < 8 * n + 4 →
          (val (f09Encode (.b i))).pathSet r = false)) ∧ (∀ (i : Fin (2 * n)), K ≤ i.val →
      ∀ r : Fin (12 * n + 11), 4 * n + 2 * i.val + 4 ≤ r.val →
        (val (f09Encode (.b i))).pathSet r = (val (f09Encode .r)).pathSet r) ∧
    (∀ (i : Fin (2 * n)) (r : Fin (12 * n + 11)), 4 * n + 2 * i.val + 5 ≤ r.val →
      (val (f09Encode (.a i))).pathSet r = (val (f09Encode (.b i))).pathSet r) ∧ (∀ (i : Fin (2 * n)),
        (val (f09Encode (.a i))).pathSet ⟨4 * n + 2 * i.val + 4, by have := i.isLt; omega⟩ = true) := by
  intro val; obtain ⟨_, _, _, _, hrMid⟩ := f09_midBand_upperReach_false hv
  have hcLo : ∀ r : Fin (12 * n + 11), 4 * n + 3 ≤ r.val → r.val < 8 * n + 4 →
      (val (f09Encode .c)).pathSet r = false := fun r hr1 hr2 => by
    dsimp only [val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]
    dsimp only [f09CfgEvenNode]; rw [f09_bool_ite_false hcR, hrMid r hr1 (by omega)]; exact decide_eq_false (by omega)
  have hcAt : (val (f09Encode .c)).pathSet ⟨8 * n + 4, by omega⟩ = true := f09_decide_hit hv (by intro h; cases h) rfl
  have hbLtAux : ∀ k : Nat, ∀ i : Fin (2 * n), i.val ≤ k → i.val < K → (∀ r : Fin (12 * n + 11), 8 * n + 4 ≤ r.val →
          (val (f09Encode (.b i))).pathSet r = (val (f09Encode .c)).pathSet r) ∧
      (∀ r : Fin (12 * n + 11), 4 * n + 2 * i.val + 4 ≤ r.val → r.val < 8 * n + 4 →
        (val (f09Encode (.b i))).pathSet r = false) := by
    have hbBase : ∀ i : Fin (2 * n), i.val < K → i.val = 0 → (∀ r : Fin (12 * n + 11), 8 * n + 4 ≤ r.val →
            (val (f09Encode (.b i))).pathSet r = (val (f09Encode .c)).pathSet r) ∧
        (∀ r : Fin (12 * n + 11), 4 * n + 2 * i.val + 4 ≤ r.val → r.val < 8 * n + 4 →
          (val (f09Encode (.b i))).pathSet r = false) := fun i hiK hi0 => by
      have hb0 : cfg.bTarget i = .c := by rw [hbLt i hiK, f09BPred_zero i hi0]
      refine ⟨fun r _ => ?_, fun r hr1 hr2 => ?_⟩ <;> (
        dsimp only [val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]
        dsimp only [f09CfgEvenNode]; rw [hb0])
      exact hcLo r (by omega) hr2
    intro k; induction k with
    | zero => intro i _ hiK; exact hbBase i hiK (by omega)
    | succ _ ih =>
        intro i _ hiK; have := i.isLt; by_cases hi0 : i.val = 0
        · exact hbBase i hiK hi0
        · let i' : Fin (2 * n) := ⟨i.val - 1, by omega⟩
          have hbP : cfg.bTarget i = .b i' := by rw [hbLt i hiK, f09BPred_succ i hi0]
          have ih' := ih i' (by dsimp [i']; omega) (by dsimp [i']; omega)
          refine ⟨fun r hr => ?_, fun r hr1 hr2 => ?_⟩ <;> (
            dsimp only [val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]
            dsimp only [f09CfgEvenNode]; rw [hbP])
          · exact ih'.1 r hr
          · exact ih'.2 r (by dsimp [i']; omega) hr2
  refine ⟨hcLo, hcAt, fun i hi => hbLtAux (2 * n) i (Nat.le_of_lt i.isLt) hi, (fun i hiK r _ => by
      have := i.isLt; dsimp only [val]
      rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]; rw [hbGe i hiK]),
    (fun i r _ => by have := i.isLt; dsimp only [val]
                     rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]; rfl),
    fun i => f09_decide_hit hv (by intro h; cases h) rfl⟩

/-- When `cToS = true` and `∀ i, cfg.bTarget i = .s ∨ (cfg.bTarget i = f09BPred i)`,
`.c`, `.b i`, and `.a i` agree with `.s` strictly above `8 * n + 6` (missing `8 * n + 8`). -/
theorem f09_bca_exitS_spec {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (hcS : cfg.cToS = true) (hbSR : ∀ i : Fin (2 * n), cfg.bTarget i = .s ∨ cfg.bTarget i = f09BPred i) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    (∀ r : Fin (12 * n + 11), 8 * n + 7 ≤ r.val → (val (f09Encode .c)).pathSet r = (val (f09Encode .s)).pathSet r) ∧
    (∀ (i : Fin (2 * n)) (r : Fin (12 * n + 11)), 8 * n + 7 ≤ r.val →
      (val (f09Encode (.b i))).pathSet r = (val (f09Encode .s)).pathSet r) ∧
    (∀ (i : Fin (2 * n)) (r : Fin (12 * n + 11)), 8 * n + 7 ≤ r.val →
      (val (f09Encode (.a i))).pathSet r = (val (f09Encode .s)).pathSet r) := by
  intro val
  have hcEq : ∀ r : Fin (12 * n + 11), 8 * n + 7 ≤ r.val →
      (val (f09Encode .c)).pathSet r = (val (f09Encode .s)).pathSet r := fun r _ => by
    dsimp only [val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]
    dsimp only [f09CfgEvenNode]; rw [f09_bool_ite_true hcS]
  have hbAux : ∀ (k : Nat) (i : Fin (2 * n)) (r : Fin (12 * n + 11)), i.val ≤ k → 8 * n + 7 ≤ r.val →
      (val (f09Encode (.b i))).pathSet r = (val (f09Encode .s)).pathSet r := by
    intro k; induction k with
    | zero => intro i r _ hr; dsimp only [val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]
              dsimp only [f09CfgEvenNode]; rcases hbSR i with hb | hb
              · rw [hb]
              · rw [hb, f09BPred_zero i (by omega)]; exact hcEq r hr
    | succ _ ih =>
        intro i r _ hr; have := i.isLt; dsimp only [val]
        rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
        rcases hbSR i with hb | hb
        · rw [hb]
        · rw [hb]; by_cases hi0 : i.val = 0
          · rw [f09BPred_zero i hi0]; exact hcEq r hr
          · rw [f09BPred_succ i hi0]; exact ih ⟨i.val - 1, by omega⟩ r (by dsimp; omega) hr
  have hbEq : ∀ (i : Fin (2 * n)) (r : Fin (12 * n + 11)), 8 * n + 7 ≤ r.val →
      (val (f09Encode (.b i))).pathSet r = (val (f09Encode .s)).pathSet r :=
    fun i r hr => hbAux (2 * n) i r (Nat.le_of_lt i.isLt) hr
  exact ⟨hcEq, hbEq, fun i r hr => by
    have := i.isLt; dsimp only [val];
    rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
    exact hbEq i r hr⟩

/-- Largest upper-band gadget index `< hi` that is either `m` or a set bit `w > m` of `B`. -/
def maxUpperBit (B m : Nat) : Nat → Nat
  | 0 => m
  | hi + 1 => if (hi = m ∨ (m < hi ∧ f09Bit B hi = true)) then hi else maxUpperBit B m hi

/-- Specification of `maxUpperBit B m hi`. -/
theorem maxUpperBit_spec (B m : Nat) : ∀ (hi : Nat), m < hi →
      let w := maxUpperBit B m hi
      m ≤ w ∧ w < hi ∧ (w = m ∨ (m < w ∧ f09Bit B w = true)) ∧ ∀ v : Nat, w < v → v < hi → ¬ (m < v ∧ f09Bit B v = true)
  | 0, h => False.elim (by omega)
  | hi + 1, hm => by
      dsimp only [maxUpperBit]; by_cases hc : hi = m ∨ (m < hi ∧ f09Bit B hi = true)
      · rw [f09_ite_pos hc]
        exact ⟨by rcases hc with rfl | ⟨_, _⟩ <;> omega, Nat.lt_succ_self hi, hc, fun _ _ _ => False.elim (by omega)⟩
      · rw [f09_ite_neg hc]
        have hmLt : m < hi := by rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with h | rfl; exact h
                                 exact False.elim (hc (Or.inl rfl))
        obtain ⟨h1, h2, h3, h4⟩ := maxUpperBit_spec B m hi hmLt
        refine ⟨h1, Nat.lt_succ_of_lt h2, h3, fun v hv1 _ => ?_⟩
        by_cases hvi : v = hi
        · subst hvi; intro hbad; exact hc (Or.inr hbad)
        · exact h4 v hv1 (by omega)

/-- Generalized bit-visit helper: `some m` hits `8 * n + 4 * w + off` (`off ∈ {9, 11, 12}`) whenever
`w = m` or `m < w ∧ f09Bit B w = true`. -/
theorem f09UpperHit_visits_node {n : Nat} {cfg : F09Cfg n}
    (hkUp : ∀ j u : Fin n, cfg.kNext j = some u → j.val < u.val)
    (B : Nat) (m : Fin n) (hmK : cfg.kNext m = f09NextOne n B m)
    (hkB : ∀ u : Fin n, m.val < u.val → f09Bit B u.val = true → cfg.kNext u = f09NextOne n B u)
    (w : Fin n) (hw : w = m ∨ (m.val < w.val ∧ f09Bit B w.val = true))
    (off : Nat) (hoff : off = 9 ∨ off = 11 ∨ off = 12) : f09UpperHit cfg (some m) (8 * n + 4 * w.val + off) = true := by
  rcases hw with rfl | ⟨hmw, hbw⟩
  · dsimp [f09UpperHit, upperFromAux]; rcases hoff with rfl | rfl | rfl <;> simp
  · rw [f09UpperHit_step_above_kUp hkUp m _ (by omega), hmK]; dsimp only [f09NextOne]
    have haux : ∀ (d lo : Nat), d = w.val - lo → m.val < lo → lo ≤ w.val →
        f09UpperHit cfg (findBitFromAux n B (n - lo) lo) (8 * n + 4 * w.val + off) = true := by
      intro d; induction d with
      | zero => intro lo _ _ _; have heq : lo = w.val := by omega
                subst heq; rw [findBitFromAux_step n B (n - w.val) w.val w.isLt (by omega), f09_bool_ite_true hbw]
                dsimp [f09UpperHit, upperFromAux]; rcases hoff with rfl | rfl | rfl <;> simp
      | succ _ ih =>
          intro lo _ _ _; have hloN : lo < n := Nat.lt_trans (by omega) w.isLt
          rw [findBitFromAux_step n B (n - lo) lo hloN (by omega)]; by_cases hb : f09Bit B lo = true
          · rw [f09_bool_ite_true hb, f09UpperHit_step_above_kUp hkUp ⟨lo, hloN⟩ _ (by
                dsimp; rcases hoff with rfl | rfl | rfl <;> omega), hkB ⟨lo, hloN⟩ (by dsimp; omega) hb]
            exact ih (lo + 1) (by omega) (by omega) (by omega)
          · rw [f09_bool_ite_false (Bool.eq_false_iff.mpr hb)]; exact ih (lo + 1) (by omega) (by omega) (by omega)
    exact haux (w.val - (m.val + 1)) (m.val + 1) rfl (by omega) hmw

/-- Every bit `w = m` or `w > m` set in `B` is hit at `8 * n + 4 * w + 12` from `some m`. -/
theorem f09UpperHit_visits_bit {n : Nat} {cfg : F09Cfg n} (hkUp : ∀ j u : Fin n, cfg.kNext j = some u → j.val < u.val)
    (B : Nat) (m : Fin n) (hmK : cfg.kNext m = f09NextOne n B m)
    (hkB : ∀ u : Fin n, m.val < u.val → f09Bit B u.val = true → cfg.kNext u = f09NextOne n B u)
    (w : Fin n) (hw : w = m ∨ (m.val < w.val ∧ f09Bit B w.val = true)) :
    f09UpperHit cfg (some m) (8 * n + 4 * w.val + 12) = true :=
  f09UpperHit_visits_node hkUp B m hmK hkB w hw 12 (Or.inr (Or.inr rfl))

/-- Strictly above `w = maxUpperBit B m hi`, `f09UpperHit cfg (some m) r` agrees with
`f09UpperHit cfg (findBitFromAux n B (n - hi) hi) r`. -/
theorem f09UpperHit_from_m_eq_hi {n : Nat} {cfg : F09Cfg n}
    (hkUp : ∀ j u : Fin n, cfg.kNext j = some u → j.val < u.val)
    (B : Nat) (m : Fin n) (hmK : cfg.kNext m = f09NextOne n B m)
    (hkB : ∀ u : Fin n, m.val < u.val → f09Bit B u.val = true → cfg.kNext u = f09NextOne n B u)
    (hi : Nat) (hmn : m.val < hi) (hin : hi ≤ n) (r : Nat) (hr : 8 * n + 4 * (maxUpperBit B m.val hi) + 12 < r) :
    f09UpperHit cfg (some m) r = f09UpperHit cfg (findBitFromAux n B (n - hi) hi) r := by
  let w := maxUpperBit B m.val hi; obtain ⟨hmw, _, _, hnone⟩ := maxUpperBit_spec B m.val hi hmn
  rw [f09UpperHit_step_above_kUp hkUp m r (by have : m.val ≤ w := hmw; omega), hmK]; dsimp only [f09NextOne]
  have aux : ∀ (d lo : Nat), d = hi - lo → m.val < lo → lo ≤ hi →
      f09UpperHit cfg (findBitFromAux n B (n - lo) lo) r = f09UpperHit cfg (findBitFromAux n B (n - hi) hi) r := by
    intro d; induction d with
    | zero => intro lo _ _ _; have heq : lo = hi := by omega
              subst heq; rfl
    | succ _ ih =>
        intro lo _ hml _; have hloN : lo < n := Nat.lt_of_lt_of_le (by omega) hin
        rw [findBitFromAux_step n B (n - lo) lo hloN (by omega)]; by_cases hb : f09Bit B lo = true
        · have hlow : lo ≤ w := by
            by_cases hgt : w < lo; exact False.elim (hnone lo hgt (by omega) ⟨hml, hb⟩); omega
          have hgtLo : 8 * n + 4 * lo + 12 < r := by have : w = maxUpperBit B m.val hi := rfl; omega
          rw [f09_bool_ite_true hb, f09UpperHit_step_above_kUp hkUp ⟨lo, hloN⟩ r hgtLo,
              hkB ⟨lo, hloN⟩ (by dsimp; omega) hb]
          exact ih (lo + 1) (by omega) (by omega) (by omega)
        · rw [f09_bool_ite_false (Bool.eq_false_iff.mpr hb)]; exact ih (lo + 1) (by omega) (by omega) (by omega)
  exact aux (hi - (m.val + 1)) (m.val + 1) rfl (by omega) hmn

/-- Upper-band `(8 * n + 9 ≤ r)` equivalence of `.f u` to `f09UpperHit cfg (some u)` whenever
`f09EActive cfg u = true`. -/
theorem f09_f_upperBand_spec {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (u : Fin n) (huA : f09EActive cfg u = true) (r : Fin (12 * n + 11)) (hr : 8 * n + 9 ≤ r.val) :
    (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode (.f u))).pathSet r =
      f09UpperHit cfg (some u) r.val := by
  obtain ⟨_, _, hkAll, hhUp, _, _, _⟩ := f09_upperBand_spec hv; have huLt := u.isLt
  rw [f09Cfg_pathSet_step hv (.f u) (by intro h; cases h) r, f09CfgStepNode_odd cfg rfl,
      f09_decide_eq_prio r (.f u) (8 * n + 4 * u.val + 11) rfl]; dsimp only [f09CfgOddNode]
  rw [f09_step_odd_val hv (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
  dsimp only [f09CfgOddNode]; rw [f09_bool_ite_true huA, hhUp u r hr, hkAll u r hr];
  dsimp only [f09UpperHit, upperFromAux]
  rw [upperFromAux_fuel_ge hv n (n + 1) (cfg.kNext u) r.val (by cases hkv : cfg.kNext u with
    | none => exact ⟨by omega, by omega⟩
    | some v => have := (hv.kUp u v hkv).1; have := v.isLt; exact ⟨by omega, by omega⟩)]
  simp only [Bool.or_left_comm, Bool.or_assoc]

/-- Direct upper-band `vjLt` comparison from uniform `f09UpperHit` characterizations above `8*n + 8`. -/
theorem f09_vjLt_upper_diff {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (x y : F09Node n) (U₁ U₂ : Nat → Bool)
    (hx : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)).pathSet r = U₁ r.val)
    (hy : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode y)).pathSet r = U₂ r.val)
    (r₀ : Fin (12 * n + 11)) (hgt : 8 * n + 9 ≤ r₀.val) (hpar : r₀.val % 2 = 0)
    (hagree : ∀ r' : Fin (12 * n + 11), r₀.val < r'.val → U₁ r'.val = U₂ r'.val)
    (hxF : U₁ r₀.val = false) (hyT : U₂ r₀.val = true) :
    vjLt (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x))
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode y)) :=
  f09_vjLt_even_diff hv x y r₀ (fun r' hr' => by rw [hx r' (by omega), hy r' (by omega), hagree r' hr'])
    hpar (by rw [hx r₀ hgt, hxF]) (by rw [hy r₀ hgt, hyT])

/-- Universal upper-band optimality theorem for active gadget `m` (`eActive m = true`) whose
`kNext` chain matches `B` on `(m, n)`: `.f m` (and `.g m` when `gOn m = true`) beat `.p`,
skipped `u < m`, and active `u > m`. -/
theorem f09_upperBest_gt {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (B : Nat) (m : Fin n) (hmA : f09EActive cfg m = true) (hmK : cfg.kNext m = f09NextOne n B m)
    (hkB : ∀ u : Fin n, m.val < u.val → f09Bit B u.val = true → cfg.kNext u = f09NextOne n B u) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    (vjLt (val (f09Encode .p)) (val (f09Encode (.f m)))) ∧
    (cfg.gOn m = true → vjLt (val (f09Encode .p)) (val (f09Encode (.g m)))) ∧
    (∀ u : Fin n, u.val < m.val → f09EActive cfg u = true →
        f09UpperHit cfg (cfg.kNext u) (8 * n + 4 * m.val + 12) = false →
      (∀ r : Nat, 8 * n + 4 * m.val + 12 < r → f09UpperHit cfg (cfg.kNext u) r = f09UpperHit cfg (cfg.kNext m) r) →
      vjLt (val (f09Encode (.f u))) (val (f09Encode (.f m))) ∧
      (cfg.gOn m = true → cfg.gOn u = true → vjLt (val (f09Encode (.g u))) (val (f09Encode (.g m))))) ∧
    (∀ u : Fin n, m.val < u.val → f09Bit B u.val = true → f09EActive cfg u = true → cfg.kNext u = f09NextOne n B u →
      vjLt (val (f09Encode (.f u))) (val (f09Encode (.f m))) ∧
      (cfg.gOn m = true → cfg.gOn u = true → vjLt (val (f09Encode (.g u))) (val (f09Encode (.g m))))) := by
  intro val; obtain ⟨hpUp, _, _, _, hgUp, _, _⟩ := f09_upperBand_spec hv
  have hkUp : ∀ a b : Fin n, cfg.kNext a = some b → a.val < b.val := fun a b h => (hv.kUp a b h).1
  have hmF := f09_f_upperBand_spec hv m hmA
  have hmGfn : cfg.gOn m = true → ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (val (f09Encode (.g m))).pathSet r = f09UpperHit cfg (some m) r.val := fun hmG r hr => by
    rw [hgUp m r hmA hr, f09_bool_ite_true hmG]
  have hpSpec : ∀ (x : F09Node n), (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (val (f09Encode x)).pathSet r = f09UpperHit cfg (some m) r.val) →
      vjLt (val (f09Encode .p)) (val (f09Encode x)) := fun x hx => by
    let w := maxUpperBit B m.val n; obtain ⟨hmw, hwn, hwDisj, _⟩ := maxUpperBit_spec B m.val n m.isLt
    refine f09_vjLt_upper_diff hv .p x (f09UpperHit cfg none) (f09UpperHit cfg (some m)) hpUp hx
      ⟨8 * n + 4 * w + 12, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun r' hr' => by
        dsimp at hr'; rw [f09UpperHit_from_m_eq_hi hkUp B m hmK hkB n m.isLt (Nat.le_refl _) r'.val hr',
          show findBitFromAux n B (n - n) n = none by rw [Nat.sub_self]; rfl])
      (by dsimp [f09UpperHit, upperFromAux]; exact decide_eq_false (by omega))
      (f09UpperHit_visits_bit hkUp B m hmK hkB ⟨w, hwn⟩ (by rcases hwDisj with hwm | h; exact Or.inl (Fin.ext hwm);
                                                            exact Or.inr h))
  have hSkip : ∀ (u : Fin n) (x y : F09Node n), u.val < m.val →
      (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val → (val (f09Encode x)).pathSet r = f09UpperHit cfg (some u) r.val) →
      (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val → (val (f09Encode y)).pathSet r = f09UpperHit cfg (some m) r.val) →
      f09UpperHit cfg (cfg.kNext u) (8 * n + 4 * m.val + 12) = false →
      (∀ r : Nat, 8 * n + 4 * m.val + 12 < r → f09UpperHit cfg (cfg.kNext u) r = f09UpperHit cfg (cfg.kNext m) r) →
      vjLt (val (f09Encode x)) (val (f09Encode y)) := fun u x y hum hx hy huF huEq =>
    f09_vjLt_upper_diff hv x y (f09UpperHit cfg (some u)) (f09UpperHit cfg (some m))
      hx hy ⟨8 * n + 4 * m.val + 12, by have := m.isLt; omega⟩ (by dsimp; omega) (by dsimp; omega)
      (fun r' hr' =>
          by dsimp at hr'; rw [f09UpperHit_step_above hv u r'.val (by omega), f09UpperHit_step_above hv m r'.val hr',
              huEq r'.val hr'])
      (by rw [f09UpperHit_step_above hv u (8 * n + 4 * m.val + 12) (by omega)]; exact huF)
      (by dsimp [f09UpperHit, upperFromAux]; simp)
  have hHi : ∀ (u : Fin n) (x y : F09Node n), m.val < u.val → f09Bit B u.val = true →
      (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val → (val (f09Encode x)).pathSet r = f09UpperHit cfg (some u) r.val) →
      (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val → (val (f09Encode y)).pathSet r = f09UpperHit cfg (some m) r.val) →
      vjLt (val (f09Encode x)) (val (f09Encode y)) := fun u x y hmu hbu hx hy => by
    let w := maxUpperBit B m.val u.val; obtain ⟨hmw, hwu, hwDisj, _⟩ := maxUpperBit_spec B m.val u.val hmu
    refine f09_vjLt_upper_diff hv x y (f09UpperHit cfg (some u)) (f09UpperHit cfg (some m))
      hx hy ⟨8 * n + 4 * w + 12, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun r' hr' => by
        dsimp at hr'; rw [f09UpperHit_from_m_eq_hi hkUp B m hmK hkB u.val hmu (Nat.le_of_lt u.isLt) r'.val hr',
          findBitFromAux_step n B (n - u.val) u.val u.isLt (by omega), f09_bool_ite_true hbu])
      (f09UpperHit_lt_false hkUp u.val (Nat.le_of_lt u.isLt) (some u) (8 * n + 4 * w + 12) (fun v hv =>
            by cases hv; exact Nat.le_refl _) (by omega))
      (f09UpperHit_visits_bit hkUp B m hmK hkB ⟨w, Nat.lt_trans hwu u.isLt⟩
        (by rcases hwDisj with hwm | h; exact Or.inl (Fin.ext hwm); exact Or.inr h))
  refine ⟨hpSpec (.f m) hmF, fun hmG => hpSpec (.g m) (hmGfn hmG),
    fun u hum huA huF huEq => ⟨hSkip u (.f u) (.f m) hum (f09_f_upperBand_spec hv u huA) hmF huF huEq,
      fun hmG hug =>
        hSkip u (.g u) (.g m) hum (fun r hr => by rw [hgUp u r huA hr, f09_bool_ite_true hug]) (hmGfn hmG) huF huEq⟩,
    fun u hmu hbu huA _ => ⟨hHi u (.f u) (.f m) hmu hbu (f09_f_upperBand_spec hv u huA) hmF,
      fun hmG hug =>
        hHi u (.g u) (.g m) hmu hbu (fun r hr => by rw [hgUp u r huA hr, f09_bool_ite_true hug]) (hmGfn hmG)⟩⟩

/-- Active `m` also strictly beats inactive `u > m` (`f09Bit B u = false`, `eActive u = false`):
`.f m` beats `.f u` at `8 * n + 4 * u + 11` and (when `gOn m = true`, `gOn u = false`) `.g m`
beats `.g u` at `8 * n + 4 * u + 9` when `kNext u = f09NextOne n B u`. -/
theorem f09_upperBest_inactive_gt {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (B : Nat) (m : Fin n) (hmA : f09EActive cfg m = true) (hmK : cfg.kNext m = f09NextOne n B m)
    (hkB : ∀ u : Fin n, m.val < u.val → f09Bit B u.val = true → cfg.kNext u = f09NextOne n B u)
    (u : Fin n) (hmu : m.val < u.val) (hbuF : f09Bit B u.val = false)
    (huAF : f09EActive cfg u = false) (huK : cfg.kNext u = f09NextOne n B u) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    vjLt (val (f09Encode (.f u))) (val (f09Encode (.f m))) ∧
    (cfg.gOn m = true → cfg.gOn u = false → vjLt (val (f09Encode (.g u))) (val (f09Encode (.g m)))) := by
  intro val; have hmLt := m.isLt; have huLt := u.isLt; obtain ⟨_, _, hkAll, _, hgUp, _, _⟩ := f09_upperBand_spec hv
  have hkUp : ∀ a b : Fin n, cfg.kNext a = some b → a.val < b.val := fun a b h => (hv.kUp a b h).1
  have hmF := f09_f_upperBand_spec hv m hmA
  have hmGfn : cfg.gOn m = true → ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (val (f09Encode (.g m))).pathSet r = f09UpperHit cfg (some m) r.val := fun hmG r hr =>
        by rw [hgUp m r hmA hr, f09_bool_ite_true hmG]
  have hmU_eq : ∀ r : Nat, 8 * n + 4 * u.val + 9 ≤ r →
    f09UpperHit cfg (some m) r = f09UpperHit cfg (cfg.kNext u) r := fun r hr => by
    have hwLt := (maxUpperBit_spec B m.val u.val hmu).2.1
    rw [f09UpperHit_from_m_eq_hi hkUp B m hmK hkB u.val hmu (Nat.le_of_lt huLt) r (by omega),
        findBitFromAux_step n B (n - u.val) u.val huLt (by omega), f09_bool_ite_false hbuF,
          show n - u.val - 1 = n - (u.val + 1) by omega]
    exact congrArg (fun x => f09UpperHit cfg x r) huK.symm
  have hmU_disj : ∀ r : Nat, 8 * n + 4 * u.val + 9 ≤ r → r ≤ 8 * n + 4 * u.val + 12 →
    f09UpperHit cfg (some m) r = false := fun r hr1 hr2 => by
    rw [hmU_eq r hr1];
    exact f09UpperHit_lt_false hkUp (u.val + 1) (by omega) (cfg.kNext u) r
      (fun v hkv => by have := (hv.kUp u v hkv).1; omega) (by omega)
  refine ⟨f09_vjLt_odd_diff hv (.f u) (.f m) ⟨8 * n + 4 * u.val + 11, by omega⟩ (fun r' hr' => by
        dsimp at hr'
        rw [hmF r' (by omega), f09_f_to_d_of_inactive hv u huAF r' (by omega) (by omega),
            f09_d_inactive_upper hv u huAF r' (by omega)]
        by_cases hgt : 8 * n + 4 * u.val + 12 < r'.val
        · rw [f09_ite_pos hgt, hmU_eq r'.val (by omega)]
        · rw [f09_ite_neg hgt]; exact (hmU_disj r'.val (by omega) (by omega)).symm)
      (by dsimp; omega) (f09_decide_hit hv (by intro h; cases h) rfl)
      (by rw [hmF _ (by dsimp; omega)]; exact hmU_disj _ (by dsimp; omega) (by dsimp; omega)),
    fun hmG huGF => f09_vjLt_odd_diff hv (.g u) (.g m) ⟨8 * n + 4 * u.val + 9, by omega⟩ (fun r' hr' => by
        dsimp at hr'; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
        rw [f09_bool_ite_false huGF, hkAll u r' (by omega), hmGfn hmG r' (by omega), decide_eq_false (by omega),
            Bool.false_or, hmU_eq r'.val (by omega)])
      (by dsimp; omega)
      (by rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]
          rw [f09_bool_ite_false huGF, hkAll u _ (by dsimp; omega), decide_eq_true rfl, Bool.true_or])
      (by rw [hmGfn hmG _ (by dsimp; omega)]; exact hmU_disj _ (by dsimp; omega) (by dsimp; omega))⟩

/-- For `1 ≤ n`, `2 ^ n - 2` is even, so `f09TrailingOnes (2 ^ n - 2) = 0`. -/
theorem f09TrailingOnes_pow_sub_two (n : Nat) (hn : 1 ≤ n) : f09TrailingOnes (2 ^ n - 2) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  rw [show 2 ^ (k + 1) - 2 = 2 * (2 ^ k - 1) by rw [Nat.pow_succ']; omega, f09TrailingOnes_even]

/-- Adjacent `switch_all` transition relation on symbolic phase tags `F09StepTag n`. -/
inductive F09NextTag (n : Nat) : F09StepTag n → F09StepTag n → Prop where
  -- Setup step `init → walk 0 0`.
  | init_walk (hn : 1 ≤ n) : F09NextTag n .init (.walk 0 0)
  -- Walk increment `walk B k → walk B (k + 1)`.
  | walk_step (hn : 1 ≤ n) (B k : Nat) (hB : B < 2 ^ n - 1) (hk : k < 2 * f09TrailingOnes B + 4) :
      F09NextTag n (.walk B k) (.walk B (k + 1))
  -- Transition from end of walk phase to `collectS B`.
  | walk_collect (hn : 1 ≤ n) (B : Nat) (hB : B < 2 ^ n - 1) :
      F09NextTag n (.walk B (2 * f09TrailingOnes B + 4)) (.collectS B)
  -- Transition `collectS B → resetR B`.
  | collect_reset (hn : 1 ≤ n) (B : Nat) (hB : B < 2 ^ n - 1) : F09NextTag n (.collectS B) (.resetR B)
  -- Transition `resetR B → walk (B + 1) 0` for intermediate counter states.
  | reset_walk (hn : 1 ≤ n) (B : Nat) (hB : B + 1 < 2 ^ n - 1) : F09NextTag n (.resetR B) (.walk (B + 1) 0)
  -- Transition `resetR (2^n - 2) → finalWalk 0` at the top counter value.
  | reset_final (hn : 1 ≤ n) : F09NextTag n (.resetR (2 ^ n - 2)) (.finalWalk 0)
  -- Final-walk increment `finalWalk k → finalWalk (k + 1)`.
  | final_step (hn : 1 ≤ n) (k : Nat) (hk : k < 2 * n) : F09NextTag n (.finalWalk k) (.finalWalk (k + 1))

/-- Safe total list lookup defaulting to `d`. -/
def listGetD {α : Type _} (d : α) : List α → Nat → α
  | [], _ => d | x :: _, 0 => x | _ :: xs, k + 1 => listGetD d xs k

/-- Safe last element of a list defaulting to `d`. -/
def f09ListLast {α : Type _} (d : α) : List α → α
  | [] => d | [x] => x | _ :: y :: xs => f09ListLast d (y :: xs)

/-- Head-with-default helper for non-empty chain joins. -/
def f09ListHeadD {α : Type _} (d : α) : List α → α
  | [] => d | x :: _ => x

/-- Binary chain predicate holding when every consecutive pair in a list satisfies `R`. -/
def F09ListChain {α : Type _} (R : α → α → Prop) : List α → Prop
  | [] => True | [_] => True | x :: y :: xs => R x y ∧ F09ListChain R (y :: xs)

/-- `f09ListLast` of a non-empty append equals the last element of the right list. -/
theorem f09ListLast_append_nonempty {α : Type _} (d : α) :
    ∀ (xs ys : List α), ys ≠ [] → f09ListLast d (xs ++ ys) = f09ListLast d ys
  | [], [], h => False.elim (h rfl) | [], _ :: _, _ => rfl | [_], _ :: _, _ => rfl
  | _ :: b :: xs, y :: ys, h => f09ListLast_append_nonempty d (b :: xs) (y :: ys) h

/-- `f09ListHeadD` of a non-empty left append equals the head element of the left list. -/
theorem f09ListHeadD_append_nonempty {α : Type _} (d : α) :
    ∀ (xs ys : List α), xs ≠ [] → f09ListHeadD d (xs ++ ys) = f09ListHeadD d xs
  | [], _, h => False.elim (h rfl) | _ :: _, _, _ => rfl

/-- Chain preservation across concatenated non-empty lists bridged at the boundary. -/
theorem f09ListChain_append {α : Type _} {R : α → α → Prop} (d : α) :
    ∀ (xs ys : List α), xs ≠ [] → ys ≠ [] → F09ListChain R xs → F09ListChain R ys →
      R (f09ListLast d xs) (f09ListHeadD d ys) → F09ListChain R (xs ++ ys)
  | [], _, h, _, _, _, _ => False.elim (h rfl)
  | [_], [], _, hy, _, _, _ => False.elim (hy rfl)
  | [_], _ :: _, _, _, _, hys, hbr => ⟨hbr, hys⟩
  | _ :: b :: xs, ys, _, hy, ⟨hab, hrest⟩, hys, hbr =>
      ⟨hab, f09ListChain_append d (b :: xs) ys (List.cons_ne_nil b xs) hy hrest hys hbr⟩

/-- Indexing consecutive pairs out of `F09ListChain R xs`. -/
theorem f09ListChain_getD {α : Type _} {R : α → α → Prop} (d : α) :
    ∀ (xs : List α), F09ListChain R xs → ∀ i : Nat, i + 1 < xs.length → R (listGetD d xs i) (listGetD d xs (i + 1))
  | [], _, _, hi => by cases hi
  | [_], _, _, hi => by dsimp [List.length] at hi; omega
  | _ :: _ :: _, ⟨hxy, _⟩, 0, _ => hxy
  | _ :: y :: xs, ⟨_, hrest⟩, i + 1, hi => f09ListChain_getD d (y :: xs) hrest i (by dsimp [List.length] at hi ⊢; omega)

/-- Per-phase tag block for counter value `B`. -/
def f09PhaseBlock (n B : Nat) : List (F09StepTag n) :=
  (List.range (2 * f09TrailingOnes B + 5)).map (fun k => F09StepTag.walk B k) ++ [.collectS B, .resetR B]

/-- Chain, head, and last invariant of `(List.range M).map f` when consecutive indices satisfy `R`. -/
theorem f09ListChain_map_range {α : Type _} {R : α → α → Prop} (d : α) (f : Nat → α) :
    ∀ M : Nat, 1 ≤ M → (∀ k : Nat, k + 1 < M → R (f k) (f (k + 1))) →
      ((List.range M).map f ≠ []) ∧ f09ListHeadD d ((List.range M).map f) = f 0 ∧
      f09ListLast d ((List.range M).map f) = f (M - 1) ∧ F09ListChain R ((List.range M).map f)
  | 0, h, _ => False.elim (by omega)
  | 1, _, _ => ⟨List.cons_ne_nil _ _, rfl, rfl, trivial⟩
  | m + 2, _, hstep => by
      obtain ⟨hne, hhd, hlast, hch⟩ := f09ListChain_map_range d f (m + 1) (by omega) (fun k hk => hstep k (by omega))
      rw [List.range_succ, List.map_append, List.map_singleton]
      refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
          (f09ListHeadD_append_nonempty d _ _ hne).trans hhd,
        f09ListLast_append_nonempty d _ _ (List.cons_ne_nil _ _),
        f09ListChain_append d _ _ hne (List.cons_ne_nil _ _) hch trivial (by rw [hlast]; exact hstep m (by omega))⟩

/-- Every consecutive pair along `f09TagList n` (`1 ≤ n`) satisfies `F09NextTag n`. -/
theorem f09TagList_chain (n : Nat) (hn : 1 ≤ n) :
    (f09TagList n ≠ []) ∧ f09ListHeadD (.init : F09StepTag n) (f09TagList n) = .init ∧
    f09ListLast (.init : F09StepTag n) (f09TagList n) = .finalWalk (2 * n) ∧
      F09ListChain (F09NextTag n) (f09TagList n) := by
  have hpow : 2 ≤ 2 ^ n := by induction hn with | refl => decide | step _ ih => rw [Nat.pow_succ]; omega
  let d0 : F09StepTag n := .init
  have hblk : ∀ B : Nat, B < 2 ^ n - 1 → (f09PhaseBlock n B ≠ []) ∧ f09ListHeadD d0 (f09PhaseBlock n B) = .walk B 0 ∧
      f09ListLast d0 (f09PhaseBlock n B) = .resetR B ∧ F09ListChain (F09NextTag n) (f09PhaseBlock n B) := fun B hB => by
    obtain ⟨hne, hhd, hlast, hch⟩ := f09ListChain_map_range d0 (F09StepTag.walk B)
      (2 * f09TrailingOnes B + 5) (by omega) (fun k hk => F09NextTag.walk_step hn B k hB (by omega))
    dsimp only [f09PhaseBlock]
    refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        (f09ListHeadD_append_nonempty d0 _ _ hne).trans hhd,
      f09ListLast_append_nonempty d0 _ _ (List.cons_ne_nil _ _),
      f09ListChain_append d0 _ _ hne (List.cons_ne_nil _ _) hch ⟨F09NextTag.collect_reset hn B hB, trivial⟩
        (by rw [hlast]; exact F09NextTag.walk_collect hn B hB)⟩
  have hmidAux : ∀ M : Nat, 1 ≤ M → M ≤ 2 ^ n - 1 → ((List.range M).flatMap (f09PhaseBlock n) ≠ []) ∧
        f09ListHeadD d0 ((List.range M).flatMap (f09PhaseBlock n)) = .walk 0 0 ∧
      f09ListLast d0 ((List.range M).flatMap (f09PhaseBlock n)) = .resetR (M - 1) ∧
      F09ListChain (F09NextTag n) ((List.range M).flatMap (f09PhaseBlock n)) := by
    intro M; induction M with
    | zero => intro h; omega
    | succ M ih =>
        intro _ hM; cases M with
        | zero =>
            rw [List.range_succ, List.range_zero, List.nil_append, List.flatMap_singleton]
            exact hblk 0 (by omega)
        | succ M' =>
            obtain ⟨hne1, hhd1, hlast1, hch1⟩ := ih (by omega) (by omega)
            obtain ⟨hne2, hhd2, hlast2, hch2⟩ := hblk (M' + 1) (by omega)
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            refine ⟨List.append_ne_nil_of_right_ne_nil _ hne2, (f09ListHeadD_append_nonempty d0 _ _ hne1).trans hhd1,
              (f09ListLast_append_nonempty d0 _ _ hne2).trans hlast2,
              f09ListChain_append d0 _ _ hne1 hne2 hch1 hch2 (by rw [hlast1, hhd2];
                                                                 exact F09NextTag.reset_walk hn M' (by omega))⟩
  obtain ⟨hmNe, hmHd, hmLast, hmCh⟩ := hmidAux (2 ^ n - 1) (by omega) (Nat.le_refl _)
  obtain ⟨hfNe, hfHd, hfLast, hfCh⟩ := f09ListChain_map_range d0 F09StepTag.finalWalk
    (2 * n + 1) (by omega) (fun k hk => F09NextTag.final_step hn k (by omega))
  refine ⟨List.append_ne_nil_of_right_ne_nil _ hfNe, rfl,
    by rw [show f09TagList n = ([d0] ++ (List.range (2 ^ n - 1)).flatMap (f09PhaseBlock n)) ++
             (List.range (2 * n + 1)).map F09StepTag.finalWalk from rfl,
           f09ListLast_append_nonempty d0 _ _ hfNe, hfLast, show 2 * n + 1 - 1 = 2 * n by omega],
    f09ListChain_append d0 ([d0] ++ (List.range (2 ^ n - 1)).flatMap (f09PhaseBlock n)) _
      (List.append_ne_nil_of_right_ne_nil _ hmNe) hfNe
      (f09ListChain_append d0 [d0] _ (List.cons_ne_nil _ _) hmNe trivial hmCh (by rw [hmHd];
                                                                                  exact F09NextTag.init_walk hn))
      hfCh (by rw [f09ListLast_append_nonempty d0 _ _ hmNe, hmLast, show 2 ^ n - 1 - 1 = 2 ^ n - 2 by omega, hfHd]
               exact F09NextTag.reset_final hn)⟩

/-- Combinatorial `bValid` inheritance for any `f09PrefixCfg`. -/
theorem f09PrefixCfg_bValid {n : Nat} {cfg₁ cfg₂ : F09Cfg n} (cut : Nat)
    (hb1 : ∀ i : Fin (2 * n), cfg₁.bTarget i = .r ∨ cfg₁.bTarget i = .s ∨ (i.val = 0 ∧ cfg₁.bTarget i = .c) ∨
      (∃ i' : Fin (2 * n), i.val = i'.val + 1 ∧ cfg₁.bTarget i = .b i'))
    (hb2 : ∀ i : Fin (2 * n), cfg₂.bTarget i = .r ∨ cfg₂.bTarget i = .s ∨ (i.val = 0 ∧ cfg₂.bTarget i = .c) ∨
      (∃ i' : Fin (2 * n), i.val = i'.val + 1 ∧ cfg₂.bTarget i = .b i')) (i : Fin (2 * n)) :
    (f09PrefixCfg cfg₁ cfg₂ cut).bTarget i = .r ∨ (f09PrefixCfg cfg₁ cfg₂ cut).bTarget i = .s ∨
    (i.val = 0 ∧ (f09PrefixCfg cfg₁ cfg₂ cut).bTarget i = .c) ∨
    (∃ i' : Fin (2 * n), i.val = i'.val + 1 ∧ (f09PrefixCfg cfg₁ cfg₂ cut).bTarget i = .b i') := by
  dsimp only [f09PrefixCfg]; split; exact hb2 i; exact hb1 i

/-- Combinatorial `dValid` inheritance for any `f09PrefixCfg`. -/
theorem f09PrefixCfg_dValid {n : Nat} {cfg₁ cfg₂ : F09Cfg n} (cut : Nat)
    (hd1 : ∀ j : Fin n, cfg₁.dTarget j = .s ∨ cfg₁.dTarget j = .r ∨ cfg₁.dTarget j = .e j ∨
      (∃ i : Fin (2 * n), i.val < 2 * j.val + 2 ∧ cfg₁.dTarget j = .a i))
    (hd2 : ∀ j : Fin n, cfg₂.dTarget j = .s ∨ cfg₂.dTarget j = .r ∨ cfg₂.dTarget j = .e j ∨
      (∃ i : Fin (2 * n), i.val < 2 * j.val + 2 ∧ cfg₂.dTarget j = .a i)) (j : Fin n) :
    (f09PrefixCfg cfg₁ cfg₂ cut).dTarget j = .s ∨ (f09PrefixCfg cfg₁ cfg₂ cut).dTarget j = .r ∨
    (f09PrefixCfg cfg₁ cfg₂ cut).dTarget j = .e j ∨
    (∃ i : Fin (2 * n), i.val < 2 * j.val + 2 ∧ (f09PrefixCfg cfg₁ cfg₂ cut).dTarget j = .a i) := by
  dsimp only [f09PrefixCfg]; split; exact hd2 j; exact hd1 j

/-- Helper showing `f09BPred i` satisfies the `bValid` disjunction. -/
theorem f09BPred_valid {n : Nat} (i : Fin (2 * n)) :
    (i.val = 0 ∧ f09BPred i = .c) ∨ (∃ i' : Fin (2 * n), i.val = i'.val + 1 ∧ f09BPred i = .b i') := by
  by_cases h0 : i.val = 0; exact Or.inl ⟨h0, f09BPred_zero i h0⟩
  exact Or.inr ⟨⟨i.val - 1, by omega⟩, by dsimp; omega, f09BPred_succ i h0⟩

/-- Helper showing `f09BPred i ≠ .s`. -/
theorem f09BPred_ne_s {n : Nat} (i : Fin (2 * n)) : f09BPred i ≠ .s := by
  rcases f09BPred_valid i with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> intro h0 <;> cases h0

/-- Tag validity implies `bValid` and `dValid` for `f09CfgOfTag n t`. -/
theorem f09Tag_bdValid {n : Nat} {t : F09StepTag n} (ht : F09TagValid n t) :
    (∀ i : Fin (2 * n), (f09CfgOfTag n t).bTarget i = .r ∨ (f09CfgOfTag n t).bTarget i = .s ∨
      (i.val = 0 ∧ (f09CfgOfTag n t).bTarget i = .c) ∨
      (∃ i' : Fin (2 * n), i.val = i'.val + 1 ∧ (f09CfgOfTag n t).bTarget i = .b i')) ∧
    (∀ j : Fin n, (f09CfgOfTag n t).dTarget j = .s ∨ (f09CfgOfTag n t).dTarget j = .r ∨
      (f09CfgOfTag n t).dTarget j = .e j ∨
      (∃ i : Fin (2 * n), i.val < 2 * j.val + 2 ∧ (f09CfgOfTag n t).dTarget j = .a i)) := by
  have hbIte : ∀ (K : Nat) (i : Fin (2 * n)), (if i.val < K then f09BPred i else (.r : F09Node n)) = .r ∨
      (if i.val < K then f09BPred i else .r) = .s ∨ (i.val = 0 ∧ (if i.val < K then f09BPred i else .r) = .c) ∨
      (∃ i' : Fin (2 * n), i.val = i'.val + 1 ∧ (if i.val < K then f09BPred i else .r) = .b i') := fun K i => by
    split; exact Or.inr (Or.inr (f09BPred_valid i)); exact Or.inl rfl
  cases t with
  | init => exact ⟨fun i => Or.inr (Or.inr (f09BPred_valid i)), fun _ => Or.inl rfl⟩
  | finalWalk k => exact ⟨hbIte k, fun _ => Or.inr (Or.inr (Or.inl rfl))⟩
  | resetR B => refine ⟨fun _ => Or.inr (Or.inl rfl), fun j => by
      dsimp only [f09CfgOfTag]; split; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl⟩
  | collectS B =>
      have hmLt := f09TrailingOnes_lt_of_lt_pow_sub_one B n ht.2
      refine ⟨hbIte (2 * f09TrailingOnes B + 5), fun j => by
        dsimp only [f09CfgOfTag]; split
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rename_i hor; have hgeM : f09TrailingOnes B < j.val := by
            by_cases hlt : j.val < f09TrailingOnes B
            · have := (f09Bit_lt_trailingOnes B B j.val (Nat.le_refl _)).1 hlt; simp_all
            · exact Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt)
                (fun heq => by have : decide (j.val = f09TrailingOnes B) = true := decide_eq_true heq.symm; simp_all)
          have h2m3 : 2 * f09TrailingOnes B + 3 < 2 * n := by have := j.isLt; omega
          rw [dite_eq_left_of_eq_true (eq_true h2m3)]
          exact Or.inr (Or.inr (Or.inr ⟨⟨2 * f09TrailingOnes B + 3, h2m3⟩, by dsimp; omega, rfl⟩))⟩
  | walk B k =>
      obtain ⟨_, hB, hk⟩ := ht; have hmLt := f09TrailingOnes_lt_of_lt_pow_sub_one B n hB
      refine ⟨hbIte k, fun j => by
        dsimp only [f09CfgOfTag]; split
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rename_i hb; have hgeM : f09TrailingOnes B ≤ j.val := by
            by_cases hlt : j.val < f09TrailingOnes B
            · have := (f09Bit_lt_trailingOnes B B j.val (Nat.le_refl _)).1 hlt; simp_all
            · omega
          split; exact Or.inr (Or.inr (Or.inl rfl)); split; exact Or.inr (Or.inl rfl)
          split; exact Or.inr (Or.inr (Or.inr ⟨⟨2 * j.val + 1, by have := j.isLt; omega⟩, by dsimp; omega, rfl⟩))
          have hk2n : k - 2 < 2 * n := by have := j.isLt; omega
          rw [dite_eq_left_of_eq_true (eq_true hk2n)]
          exact Or.inr (Or.inr (Or.inr ⟨⟨k - 2, hk2n⟩, by dsimp; omega, rfl⟩))⟩

/-- `f09UpperHit` agreement between `f09FirstOne n B` and `f09NextOne n B j` above `h_j`. -/
theorem f09_upperHit_B_fo {n : Nat} {cfg : F09Cfg n}
    (hkUp : ∀ a b : Fin n, cfg.kNext a = some b → a.val < b.val) (B : Nat)
    (hkB : ∀ u : Fin n, f09Bit B u.val = true → cfg.kNext u = f09NextOne n B u)
    (j : Fin n) (hjF : f09Bit B j.val = false) (r : Nat) (hr : 8 * n + 4 * j.val + 12 < r) :
    f09UpperHit cfg (f09FirstOne n B) r = f09UpperHit cfg (f09NextOne n B j) r :=
  f09UpperHit_findBitFrom_eq hkUp B 0 (fun u _ hb => hkB u hb) j hjF r hr
    (j.val + 1) 0 (j.val + 1) rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)

/-- `f09UpperHit` agreement between `some m` and `f09NextOne n B j` above `h_j` for `m < j`. -/
theorem f09_upperHit_B_m {n : Nat} {cfg : F09Cfg n}
    (hkUp : ∀ a b : Fin n, cfg.kNext a = some b → a.val < b.val) (B : Nat) (m j : Fin n)
    (hmj : m.val < j.val) (hjF : f09Bit B j.val = false) (hmK : cfg.kNext m = f09NextOne n B m)
    (hkB : ∀ u : Fin n, m.val < u.val → f09Bit B u.val = true → cfg.kNext u = f09NextOne n B u)
    (r : Nat) (hr : 8 * n + 4 * j.val + 12 < r) :
    f09UpperHit cfg (some m) r = f09UpperHit cfg (f09NextOne n B j) r := by
  rw [f09UpperHit_step_above_kUp hkUp m r (by omega), hmK]
  exact f09UpperHit_findBitFrom_eq hkUp B (m.val + 1) hkB j hjF r hr
    (j.val + 1 - (m.val + 1)) (m.val + 1) (j.val + 1) rfl (Nat.le_refl _) (by omega) (Nat.le_refl _)

/-- Helper closing `F09CfgValid` when `cToS = false`, no `bTarget = .s`, no `dTarget = .s`,
`kNext = f09NextOne n B`, `rTarget = f09FirstOne n B`, and every set bit of `B` is active. -/
theorem f09CfgValid_walkNoS {n : Nat} {cfgC : F09Cfg n} (B : Nat)
    (hbV : ∀ i : Fin (2 * n), cfgC.bTarget i = .r ∨ cfgC.bTarget i = .s ∨
      (i.val = 0 ∧ cfgC.bTarget i = .c) ∨ (∃ i' : Fin (2 * n), i.val = i'.val + 1 ∧ cfgC.bTarget i = .b i'))
    (hdV : ∀ j : Fin n, cfgC.dTarget j = .s ∨ cfgC.dTarget j = .r ∨ cfgC.dTarget j = .e j ∨
      (∃ i : Fin (2 * n), i.val < 2 * j.val + 2 ∧ cfgC.dTarget j = .a i))
    (hcEq : cfgC.cToS = false) (hbNoS : ∀ i : Fin (2 * n), cfgC.bTarget i ≠ .s)
    (hdNoS : ∀ j : Fin n, cfgC.dTarget j ≠ .s) (hkEq : ∀ u : Fin n, cfgC.kNext u = f09NextOne n B u)
    (hrEq : cfgC.rTarget = f09FirstOne n B)
    (hsAct : ∀ w : Fin n, cfgC.sTarget = some w → cfgC.gOn w = true ∧ f09EActive cfgC w = true)
    (hBitAct : ∀ u : Fin n, f09Bit B u.val = true → cfgC.gOn u = true ∧ f09EActive cfgC u = true) :
    F09CfgValid cfgC := by
  refine ⟨hbV, hdV, fun _ _ _ => ⟨hcEq, hbNoS⟩, ?_, hsAct, ?_, fun j _ hds => False.elim (hdNoS j hds),
    ?_, fun j _ hds => False.elim (hdNoS j hds)⟩
  · intro j u hku; rw [hkEq j] at hku; have hsp := f09NextOne_spec hku; exact ⟨hsp.1, hBitAct u hsp.2.1⟩
  · intro m hrm; rw [hrEq] at hrm; exact hBitAct m (f09FirstOne_spec hrm).1
  · intro j hjF _ r hr
    have hbjF : f09Bit B j.val = false := by
      by_cases h : f09Bit B j.val = true; exact False.elim (by rw [(hBitAct j h).2] at hjF; cases hjF)
      exact Bool.eq_false_iff.mpr h
    rw [hrEq, hkEq j]; exact f09_upperHit_B_fo (fun a b h => by rw [hkEq a] at h; exact (f09NextOne_spec h).1)
      B (fun u _ => hkEq u) j hbjF r hr

/-- Helper closing `F09CfgValid` when all `n` gadgets are active (`B = 2^n - 1`). -/
theorem f09CfgValid_allActive {n : Nat} (hn : 1 ≤ n) {cfgC : F09Cfg n}
    (hbV : ∀ i : Fin (2 * n), cfgC.bTarget i = .r ∨ cfgC.bTarget i = .s ∨
      (i.val = 0 ∧ cfgC.bTarget i = .c) ∨ (∃ i' : Fin (2 * n), i.val = i'.val + 1 ∧ cfgC.bTarget i = .b i'))
    (hdV : ∀ j : Fin n, cfgC.dTarget j = .s ∨ cfgC.dTarget j = .r ∨ cfgC.dTarget j = .e j ∨
      (∃ i : Fin (2 * n), i.val < 2 * j.val + 2 ∧ cfgC.dTarget j = .a i))
    (hgEq : ∀ u : Fin n, cfgC.gOn u = true) (hkEq : ∀ u : Fin n, cfgC.kNext u = f09NextOne n (2 ^ n - 1) u)
    (hsEq : cfgC.sTarget = some ⟨0, hn⟩) (hrEq : cfgC.rTarget = some ⟨0, hn⟩) (hdEq : ∀ u : Fin n,
        cfgC.dTarget u = .e u) :
    F09CfgValid cfgC := by
  have hAct : ∀ u : Fin n, f09EActive cfgC u = true := fun u => by dsimp [f09EActive]; rw [hdEq u];
                                                                   exact decide_eq_true rfl
  refine ⟨hbV, hdV, (fun j _ hda => by rw [hdEq j] at hda; cases hda), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j u hku; rw [hkEq j] at hku; exact ⟨(f09NextOne_spec hku).1, hgEq u, hAct u⟩
  · intro w hsw; rw [hsEq] at hsw; have := Option.some.inj hsw; subst this; exact ⟨hgEq _, hAct _⟩
  · intro w hrw; rw [hrEq] at hrw; have := Option.some.inj hrw; subst this; exact ⟨hgEq _, hAct _⟩
  · intro j hjF; rw [hAct j] at hjF; cases hjF
  · intro j hjF; rw [hAct j] at hjF; cases hjF
  · intro j m hds; rw [hdEq j] at hds; cases hds

/-- `walk B k` never assigns `.s` to `d j`. -/
theorem f09Walk_d_ne_s {n B k : Nat} (j : Fin n) : (f09CfgOfTag n (.walk B k)).dTarget j ≠ .s := by
  dsimp only [f09CfgOfTag]; by_cases hb : f09Bit B j.val = true; simp [hb]
  rw [f09_bool_ite_false (Bool.eq_false_iff.mpr hb)]; repeat' (split <;> try (intro h; cases h))

/-- `collectS B` never assigns `.s` to `d j`. -/
theorem f09CollectS_d_ne_s {n B : Nat} (j : Fin n) : (f09CfgOfTag n (.collectS B)).dTarget j ≠ .s := by
  dsimp only [f09CfgOfTag]; by_cases hb : (f09Bit B j.val || decide (j.val = f09TrailingOnes B)) = true; simp [hb]
  rw [f09_bool_ite_false (Bool.eq_false_iff.mpr hb)]; split <;> (intro h; cases h)

/-- Shared `hbNoS` proof for `walk_step`, `walk_collect`, `reset_final`, `final_step` where both
branches of `f09PrefixCfg` use `if i < K then f09BPred i else .r`. -/
theorem f09Prefix_b_ne_s_of_ite {n K₁ K₂ cut : Nat} (i : Fin (2 * n)) :
    (if 2 * n + i.val < cut then (if i.val < K₂ then f09BPred i else (.r : F09Node n))
     else (if i.val < K₁ then f09BPred i else .r)) ≠ .s := by
  split <;> split <;> first | exact f09BPred_ne_s i | (intro h; cases h)

/-- Validity preservation (`F09CfgValid`) along EVERY prefix cut `f09PrefixCfg cfg₁ cfg₂ cut`
for EVERY transition `F09NextTag n t₁ t₂`. -/
theorem f09_nextTag_prefixValid {n : Nat} {t₁ t₂ : F09StepTag n} (hnext : F09NextTag n t₁ t₂) (cut : Nat) :
    F09CfgValid (f09PrefixCfg (f09CfgOfTag n t₁) (f09CfgOfTag n t₂) cut) := by
  have hpow_ge : ∀ m : Nat, 1 ≤ m → 2 ≤ 2 ^ m := fun m hm => by
    induction hm with | refl => decide | step _ ih => rw [Nat.pow_succ]; omega
  have htValid : F09TagValid n t₁ ∧ F09TagValid n t₂ := by
    cases hnext with
    | init_walk hn => have := hpow_ge n hn; exact ⟨hn, hn, by omega, Nat.zero_le _⟩
    | walk_step hn _ _ hB hk => exact ⟨⟨hn, hB, Nat.le_of_lt hk⟩, ⟨hn, hB, hk⟩⟩
    | walk_collect hn _ hB => exact ⟨⟨hn, hB, Nat.le_refl _⟩, ⟨hn, hB⟩⟩
    | collect_reset hn _ hB => exact ⟨⟨hn, hB⟩, ⟨hn, hB⟩⟩
    | reset_walk hn _ hB => exact ⟨⟨hn, by omega⟩, ⟨hn, hB, Nat.zero_le _⟩⟩
    | reset_final hn => have := hpow_ge n hn; exact ⟨⟨hn, by omega⟩, ⟨hn, Nat.zero_le _⟩⟩
    | final_step hn _ hk => exact ⟨⟨hn, Nat.le_of_lt hk⟩, ⟨hn, hk⟩⟩
  have hbV := f09PrefixCfg_bValid cut (f09Tag_bdValid htValid.1).1 (f09Tag_bdValid htValid.2).1
  have hdV := f09PrefixCfg_dValid cut (f09Tag_bdValid htValid.1).2 (f09Tag_bdValid htValid.2).2
  cases hnext with
  | init_walk hn =>
      let cfgC := f09PrefixCfg (f09CfgOfTag n .init) (f09CfgOfTag n (.walk 0 0)) cut
      have hkNone : ∀ u, cfgC.kNext u = none := fun u => by
        dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split; exact f09NextOne_zero n u; rfl
      have hsNone : cfgC.sTarget = none := by
        dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split; exact f09FirstOne_zero n; rfl
      have hrNone : cfgC.rTarget = none := by
        dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split; exact f09FirstOne_zero n; rfl
      have hdSR : ∀ j : Fin n, cfgC.dTarget j = .s ∨ cfgC.dTarget j = .r := fun j => by
        dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; by_cases hc : 2 * j.val < cut
        · rw [f09_ite_pos hc, f09_bool_ite_false (f09Bit_zero j.val), f09TrailingOnes_even 0, f09_ite_neg (by omega)]
          exact Or.inr rfl
        · rw [f09_ite_neg hc]; exact Or.inl rfl
      refine ⟨hbV, hdV, (fun j _ hda => by rcases hdSR j with h | h <;> rw [h] at hda <;> cases hda),
        (fun j _ hku => by rw [hkNone j] at hku; cases hku), (fun _ hsm => by rw [hsNone] at hsm; cases hsm),
        (fun _ hrm => by rw [hrNone] at hrm; cases hrm), (fun j _ _ _ _ => by rw [hsNone, hkNone j]),
        (fun j _ _ _ _ => by rw [hrNone, hkNone j]), (fun _ _ _ hsm => by rw [hsNone] at hsm; cases hsm)⟩
  | walk_step hn B k hB hk =>
      let cfgC := f09PrefixCfg (f09CfgOfTag n (.walk B k)) (f09CfgOfTag n (.walk B (k + 1))) cut
      have hBitAct : ∀ u : Fin n, f09Bit B u.val = true → cfgC.gOn u = true ∧ f09EActive cfgC u = true := fun u hu =>
        ⟨by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split <;> exact hu, by
          dsimp [f09EActive]
          rw [show cfgC.dTarget u = .e u by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split <;> rfl]
          exact decide_eq_true rfl⟩
      refine f09CfgValid_walkNoS B hbV hdV (by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split <;> rfl)
        f09Prefix_b_ne_s_of_ite (fun j => by dsimp [cfgC, f09PrefixCfg]; split <;> exact f09Walk_d_ne_s j)
        (fun u => by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split <;> rfl)
        (by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split <;> rfl) (fun w hsw => hBitAct w
          (f09FirstOne_spec (by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag] at hsw; split at hsw <;> exact hsw)).1) hBitAct
  | walk_collect hn B hB =>
      let mVal := f09TrailingOnes B; have hmLt := f09TrailingOnes_lt_of_lt_pow_sub_one B n hB
      let m : Fin n := ⟨mVal, hmLt⟩
      let cfgC := f09PrefixCfg (f09CfgOfTag n (.walk B (2 * mVal + 4))) (f09CfgOfTag n (.collectS B)) cut
      have hdM : cfgC.dTarget m = .e m := by
        dsimp [cfgC, f09PrefixCfg, f09CfgOfTag, m]; have hmF := (f09Bit_lt_trailingOnes B B mVal (Nat.le_refl _)).2 rfl
        split; exact f09_bool_ite_true (Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true rfl))) _ _
        rw [f09_bool_ite_false hmF, f09_ite_pos ⟨rfl, rfl⟩]
      have hmAct : f09EActive cfgC m = true := by dsimp [f09EActive]; rw [hdM]; exact decide_eq_true rfl
      have hBitAct : ∀ u : Fin n, f09Bit B u.val = true → cfgC.gOn u = true ∧ f09EActive cfgC u = true := fun u hu =>
        ⟨by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split; rw [hu]; rfl; exact hu, by
          have hdU : cfgC.dTarget u = .e u := by
            dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split
            · exact f09_bool_ite_true (Bool.or_eq_true _ _ |>.mpr (Or.inl hu)) _ _
            · rfl
          dsimp [f09EActive]; rw [hdU]; exact decide_eq_true rfl⟩
      refine f09CfgValid_walkNoS B hbV hdV (by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split <;> rfl)
        f09Prefix_b_ne_s_of_ite (fun j => by dsimp [cfgC, f09PrefixCfg]; split; exact f09CollectS_d_ne_s j;
                                             exact f09Walk_d_ne_s j)
        (fun u => by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split <;> rfl)
        (by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split <;> rfl) (fun w hsw => by
          dsimp [cfgC, f09PrefixCfg, f09CfgOfTag, mVal] at hsw; split at hsw
          · have hw : w = m := (Option.some.inj hsw).symm; subst hw
            refine ⟨by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag, m, mVal]
                       rw [f09_ite_pos (by omega), decide_eq_true rfl, Bool.or_true], hmAct⟩
          · exact hBitAct w (f09FirstOne_spec hsw).1) hBitAct
  | collect_reset hn B hB =>
      let mVal := f09TrailingOnes B; have hmLt := f09TrailingOnes_lt_of_lt_pow_sub_one B n hB
      let m : Fin n := ⟨mVal, hmLt⟩
      let cfgC := f09PrefixCfg (f09CfgOfTag n (.collectS B)) (f09CfgOfTag n (.resetR B)) cut
      have hgEq : ∀ u, cfgC.gOn u = (f09Bit B u.val || decide (u.val = mVal)) := fun u => by
        dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split <;> rfl
      have hsEq : cfgC.sTarget = some m := by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag, m, mVal]; split <;> rfl
      have hdM : cfgC.dTarget m = .e m := by
        dsimp [cfgC, f09PrefixCfg, f09CfgOfTag, m]; split
        · exact f09_bool_ite_true ((f09Bit_succ_spec B mVal).2.1 rfl) _ _
        · exact f09_bool_ite_true (Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true rfl))) _ _
      have hmAct : f09EActive cfgC m = true := by dsimp [f09EActive]; rw [hdM]; exact decide_eq_true rfl
      have hmG : cfgC.gOn m = true := by rw [hgEq]; dsimp [m, mVal]; rw [decide_eq_true rfl, Bool.or_true]
      have hmF : f09Bit B mVal = false := (f09Bit_lt_trailingOnes B B mVal (Nat.le_refl _)).2 rfl
      have hkGeM : ∀ u : Fin n, mVal ≤ u.val → cfgC.kNext u = f09NextOne n B u := fun u hu => by
        dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split; exact f09NextOne_succ_of_ge n B u hu; rfl
      have hkUpFn : ∀ a b : Fin n, cfgC.kNext a = some b → a.val < b.val := fun a b hk => by
        dsimp [cfgC, f09PrefixCfg, f09CfgOfTag] at hk; split at hk <;> exact (f09NextOne_spec hk).1
      have hBitActHi : ∀ u : Fin n, mVal < u.val → f09Bit B u.val = true → cfgC.gOn u = true ∧
        f09EActive cfgC u = true :=
        fun u hmu hbu => ⟨by rw [hgEq, hbu]; rfl, by
          have hdU : cfgC.dTarget u = .e u := by
            dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split
            · exact f09_bool_ite_true ((f09Bit_succ_spec B u.val).2.2 hmu |>.trans hbu) _ _
            · exact f09_bool_ite_true (Bool.or_eq_true _ _ |>.mpr (Or.inl hbu)) _ _
          dsimp [f09EActive]; rw [hdU]; exact decide_eq_true rfl⟩
      have hBelowAct : ∀ u : Fin n, u.val < mVal → f09Bit B u.val = true :=
        fun u hu => (f09Bit_lt_trailingOnes B B u.val (Nat.le_refl _)).1 hu
      have hGtMOfBit : ∀ {u : Fin n}, f09Bit B u.val = true → ¬ (u.val < mVal) → mVal < u.val :=
        fun {u} hu1 hu2 => Nat.lt_of_le_of_ne (Nat.not_lt.mp hu2) (fun h2 => by rw [← h2, hmF] at hu1; cases hu1)
      have hkNotM : ∀ u : Fin n, ¬ (4 * n + 3 + u.val < cut) → cfgC.kNext u ≠ some m := fun u hcu hkM => by
        dsimp [cfgC, f09PrefixCfg, f09CfgOfTag] at hkM; rw [f09_ite_neg hcu] at hkM
        have := (f09NextOne_spec hkM).2.1; dsimp [m] at this; rw [hmF] at this; cases this
      have hActBelow : ∀ u : Fin n, u.val < mVal → ¬ (4 * n + 3 + u.val < cut) →
          cfgC.gOn u = true ∧ f09EActive cfgC u = true := fun u hum hcu => by
        have hbu := hBelowAct u hum; refine ⟨by rw [hgEq, hbu]; rfl, ?_⟩; by_cases hcU : 2 * u.val < cut
        · have hdU : cfgC.dTarget u = .s := by
            dsimp [cfgC, f09PrefixCfg, f09CfgOfTag];
            rw [f09_ite_pos hcU, f09_bool_ite_false ((f09Bit_succ_spec B u.val).1 hum)]
          dsimp [f09EActive]; rw [hdU, hsEq];
          exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hum, decide_eq_true (hkNotM u hcu)⟩
        · have hdU : cfgC.dTarget u = .e u := by
            dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; rw [f09_ite_neg hcU, f09_bool_ite_true (by rw [hbu]; rfl)]
          dsimp [f09EActive]; rw [hdU]; exact decide_eq_true rfl
      have hkNotAct : ∀ j : Fin n, mVal < j.val → f09EActive cfgC j = false → f09Bit B j.val = false :=
        fun j hmj hjF => by
        by_cases hb : f09Bit B j.val = true; exact False.elim (by rw [(hBitActHi j hmj hb).2] at hjF; cases hjF)
        exact Bool.eq_false_iff.mpr hb
      have hNotM : ∀ j : Fin n, ¬ (j.val < mVal) → f09EActive cfgC j = false → mVal < j.val :=
        fun j hjm hjF => Nat.lt_of_le_of_ne (Nat.not_lt.mp hjm)
          (fun h1 => by have hjmEq : j = m := Fin.ext h1.symm; rw [hjmEq, hmAct] at hjF; cases hjF)
      refine ⟨hbV, hdV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j i hda
        have hjGe : cut ≤ 2 * j.val := by
          by_cases hc : 2 * j.val < cut
          · dsimp [cfgC, f09PrefixCfg, f09CfgOfTag] at hda; rw [f09_ite_pos hc] at hda; split at hda <;> cases hda
          · omega
        have := j.isLt; refine ⟨by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; rw [f09_ite_neg (by omega)], fun t ht => ?_⟩
        dsimp [cfgC, f09PrefixCfg, f09CfgOfTag] at ht; rw [f09_ite_neg (by omega)] at ht; split at ht;
        exact f09BPred_ne_s t ht; cases ht
      · intro j u hku; dsimp [cfgC, f09PrefixCfg, f09CfgOfTag] at hku; by_cases hcutJ : 4 * n + 3 + j.val < cut
        · rw [f09_ite_pos hcutJ] at hku; by_cases hjm : j.val < mVal
          · rw [f09NextOne_succ_of_lt n B hB j hjm] at hku; rw [← Option.some.inj hku]; exact ⟨hjm, hmG, hmAct⟩
          · rw [f09NextOne_succ_of_ge n B j (by omega)] at hku; have hsp := f09NextOne_spec hku
            exact ⟨hsp.1, hBitActHi u (hGtMOfBit hsp.2.1 (by omega)) hsp.2.1⟩
        · rw [f09_ite_neg hcutJ] at hku; have hsp := f09NextOne_spec hku; by_cases hjm : u.val < mVal
          · exact ⟨hsp.1, hActBelow u hjm (by have := hsp.1; omega)⟩
          · exact ⟨hsp.1, hBitActHi u (hGtMOfBit hsp.2.1 hjm) hsp.2.1⟩
      · intro w hsw; rw [hsEq] at hsw; have hw := (Option.some.inj hsw).symm; subst hw; exact ⟨hmG, hmAct⟩
      · intro w hrw; dsimp [cfgC, f09PrefixCfg, f09CfgOfTag, mVal] at hrw; split at hrw
        · have hw := (Option.some.inj hrw).symm; subst hw; exact ⟨hmG, hmAct⟩
        · have hsp := f09FirstOne_spec hrw; by_cases hwm : w.val < mVal
          · exact hActBelow w hwm (by omega)
          · exact hBitActHi w (hGtMOfBit hsp.1 hwm) hsp.1
      · intro j hjF hds r hr; rw [hsEq]; by_cases hjm : j.val < mVal
        · have hkT : 4 * n + 3 + j.val < cut := by
            by_cases hc : 4 * n + 3 + j.val < cut; exact hc
            exfalso; dsimp [f09EActive] at hjF; rw [hds, hsEq] at hjF; dsimp at hjF
            rw [Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hjm, decide_eq_true (hkNotM j hc)⟩] at hjF; cases hjF
          rw [show cfgC.kNext j = some m by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; rw [f09_ite_pos hkT];
                                            exact f09NextOne_succ_of_lt n B hB j hjm]
        · have hmj := hNotM j hjm hjF; rw [hkGeM j (by omega)]
          exact f09_upperHit_B_m hkUpFn B m j hmj (hkNotAct j hmj hjF) (hkGeM m (Nat.le_refl _))
            (fun u hmu _ => hkGeM u (Nat.le_of_lt hmu)) r hr
      · intro j hjF hnds r hr
        have hcutJ : ¬ (2 * j.val < cut) := fun hc => by
          dsimp [cfgC, f09PrefixCfg, f09CfgOfTag] at hnds; rw [f09_ite_pos hc] at hnds;
          by_cases hbj : f09Bit (B + 1) j.val = true
          · have hdE : cfgC.dTarget j = .e j := by
              dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; rw [f09_ite_pos hc, f09_bool_ite_true hbj]
            have hjAct : f09EActive cfgC j = true := by dsimp [f09EActive]; rw [hdE]; exact decide_eq_true rfl
            rw [hjAct] at hjF; cases hjF
          · rw [f09_bool_ite_false (Bool.eq_false_iff.mpr hbj)] at hnds; exact hnds rfl
        have hmj : mVal < j.val := hNotM j (fun hlt => by
          have hdE : cfgC.dTarget j = .e j := by
            dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]
            rw [f09_ite_neg hcutJ, f09_bool_ite_true (by rw [hBelowAct j hlt]; rfl)]
          have hjAct : f09EActive cfgC j = true := by dsimp [f09EActive]; rw [hdE]; exact decide_eq_true rfl
          rw [hjAct] at hjF; cases hjF) hjF
        have := j.isLt
        have hrEqC : cfgC.rTarget = f09FirstOne n B := by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag];
                                                          rw [f09_ite_neg (by omega)]
        have hkEqAll : ∀ u, cfgC.kNext u = f09NextOne n B u := fun u => by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag];
                                                                           rw [f09_ite_neg (by omega)]
        rw [hrEqC, hkEqAll j]; exact f09_upperHit_B_fo hkUpFn B (fun u _ => hkEqAll u) j (hkNotAct j hmj hjF) r hr
      · intro j w _ hs hjw hkw
        have hwm : w = m := Option.some.inj (hs.symm.trans hsEq); subst hwm; dsimp [m, mVal] at hjw
        have hnotCut : ¬ (4 * n + 3 + j.val < cut) := fun hc => hkw (by
          dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; rw [f09_ite_pos hc]; exact f09NextOne_succ_of_lt n B hB j hjw)
        have hkLT : ∀ u : Fin n, j.val ≤ u.val → u.val < mVal → cfgC.kNext u = f09NextOne n B u := fun u _ _ => by
          dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; rw [f09_ite_neg (by omega)]
        have hrun : ∀ r : Nat, 8 * n + 4 * mVal + 8 < r →
          f09UpperHit cfgC (f09NextOne n B j) r = f09UpperHit cfgC (f09NextOne n B m) r :=
          fun r hr => f09UpperHit_run_to_m hkUpFn B (j.val + 1) m hmF
            (fun u _ hu => hBelowAct ⟨u, by dsimp [m] at hu; omega⟩ (by dsimp [m] at hu; exact hu))
            (fun u hu1 hu2 => hkLT u (by omega) hu2) r hr (mVal - (j.val + 1)) (j.val + 1) rfl (Nat.le_refl _) hjw
        refine ⟨?_, fun r hr => by
          rw [hkLT j (Nat.le_refl _) hjw, hkGeM m (Nat.le_refl _)]; exact hrun r (by dsimp [m] at hr; omega)⟩
        rw [hkLT j (Nat.le_refl _) hjw, hrun (8 * n + 4 * mVal + 12) (by omega)]
        exact f09UpperHit_lt_false hkUpFn (mVal + 1) (by omega) (f09NextOne n B m) _
          (fun v hv => by have := (f09NextOne_spec hv).1; dsimp [m] at this; omega) (by omega)
  | reset_walk hn B hB =>
      let mVal := f09TrailingOnes B; have hmLt := f09TrailingOnes_lt_of_lt_pow_sub_one B n (by omega)
      let m : Fin n := ⟨mVal, hmLt⟩
      let cfgC := f09PrefixCfg (f09CfgOfTag n (.resetR B)) (f09CfgOfTag n (.walk (B + 1) 0)) cut
      have hkEq : ∀ u, cfgC.kNext u = f09NextOne n (B + 1) u := fun u => by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag];
                                                                            split <;> rfl
      have hfo : f09FirstOne n (B + 1) = some m := f09FirstOne_succ n B (by omega)
      have hsEq : cfgC.sTarget = some m := by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag, m, mVal]; split; exact hfo; rfl
      have hrEq : cfgC.rTarget = some m := by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag, m, mVal]; split; exact hfo; rfl
      have hkUpFn : ∀ a b : Fin n, cfgC.kNext a = some b → a.val < b.val := fun a b hk =>
        by rw [hkEq a] at hk; exact (f09NextOne_spec hk).1
      have hBitAct : ∀ u : Fin n, f09Bit (B + 1) u.val = true → cfgC.gOn u = true ∧ f09EActive cfgC u = true :=
        fun u hbu => by
        have hmu : mVal ≤ u.val := by
          by_cases hlt : u.val < mVal; exact False.elim (by rw [(f09Bit_succ_spec B u.val).1 hlt] at hbu; cases hbu);
          omega
        refine ⟨by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split; exact hbu
                   by_cases heq : u.val = mVal; rw [heq]; dsimp [mVal]; rw [decide_eq_true rfl, Bool.or_true]
                   rw [(f09Bit_succ_spec B u.val).2.2 (by omega) |>.symm.trans hbu]; rfl, by
          dsimp [f09EActive];
          rw [show cfgC.dTarget u = .e u by dsimp [cfgC, f09PrefixCfg, f09CfgOfTag]; split <;> rfl];
          exact decide_eq_true rfl⟩
      have hMatchM : ∀ j : Fin n, f09EActive cfgC j = false → ∀ r : Nat, 8 * n + 4 * j.val + 12 < r →
          f09UpperHit cfgC (some m) r = f09UpperHit cfgC (cfgC.kNext j) r := fun j hjF r hr => by
        have hbjF : f09Bit (B + 1) j.val = false := by
          by_cases hb : f09Bit (B + 1) j.val = true; exact False.elim (by rw [(hBitAct j hb).2] at hjF; cases hjF);
          exact Bool.eq_false_iff.mpr hb
        by_cases hjm : j.val < mVal
        · rw [hkEq j, f09NextOne_succ_of_lt n B (by omega) j hjm]
        · have hmF := (f09Bit_succ_spec B mVal).2.1 rfl
          have hmj : mVal < j.val := by by_cases heq : j.val = mVal;
                                        exact False.elim (by rw [heq, hmF] at hbjF; cases hbjF); omega
          rw [hkEq j]; exact f09_upperHit_B_m hkUpFn (B + 1) m j hmj hbjF (hkEq m) (fun u _ _ => hkEq u) r hr
      refine ⟨hbV, hdV, (fun j _ hda => by
          exfalso; dsimp [cfgC, f09PrefixCfg, f09CfgOfTag] at hda; split at hda
          · by_cases hb : f09Bit (B + 1) j.val = true
            · rw [f09_bool_ite_true hb] at hda; cases hda
            · rw [f09_bool_ite_false (Bool.eq_false_iff.mpr hb)] at hda; split at hda <;> cases hda
          · split at hda <;> cases hda),
        (fun j u hku => by rw [hkEq j] at hku; have hsp := f09NextOne_spec hku; exact ⟨hsp.1, hBitAct u hsp.2.1⟩),
        (fun w hsw => by
          rw [hsEq] at hsw; have hw := (Option.some.inj hsw).symm; subst hw
          exact hBitAct m ((f09Bit_succ_spec B mVal).2.1 rfl)),
        (fun w hrw => by
          rw [hrEq] at hrw; have hw := (Option.some.inj hrw).symm; subst hw
          exact hBitAct m ((f09Bit_succ_spec B mVal).2.1 rfl)),
        (fun j hjF _ r hr => by rw [hsEq]; exact hMatchM j hjF r hr),
          (fun j hjF _ r hr => by rw [hrEq]; exact hMatchM j hjF r hr),
        (fun j w _ hs hjw hkw => by
          exfalso; apply hkw; have hwm : w = m := Option.some.inj (hs.symm.trans hsEq); subst hwm
          dsimp [m, mVal] at hjw; rw [hkEq j]; exact f09NextOne_succ_of_lt n B (by omega) j hjw)⟩
  | reset_final hn =>
      have hpow := hpow_ge n hn; have hmZ := f09TrailingOnes_pow_sub_two n hn;
      have h21 : 2 ^ n - 2 + 1 = 2 ^ n - 1 := by omega
      have hAll1 : ∀ u : Fin n, f09Bit (2 ^ n - 1) u.val = true := fun u => by
        have := (f09Bit_lt_trailingOnes (2 ^ n - 1) (2 ^ n - 1) u.val (Nat.le_refl _)).1;
        rw [f09TrailingOnes_pow_sub_one] at this; exact this u.isLt
      refine f09CfgValid_allActive hn hbV hdV (fun u => by
          dsimp [f09PrefixCfg, f09CfgOfTag]; split; rfl; rw [hmZ]; by_cases hu0 : u.val = 0
          · rw [hu0, decide_eq_true rfl, Bool.or_true]
          · have hb := (f09Bit_succ_spec (2 ^ n - 2) u.val).2.2 (by omega); rw [h21] at hb; rw [← hb, hAll1 u]; rfl)
        (fun u => by dsimp [f09PrefixCfg, f09CfgOfTag]; rw [h21]; split <;> rfl)
        (by dsimp [f09PrefixCfg, f09CfgOfTag]; split; exact f09FirstOne_all_ones n hn;
            rw [hmZ, dite_eq_left_of_eq_true (eq_true (by omega : 0 < n))])
        (by dsimp [f09PrefixCfg, f09CfgOfTag]; split; exact f09FirstOne_all_ones n hn;
            rw [hmZ, dite_eq_left_of_eq_true (eq_true (by omega : 0 < n))])
        (fun u => by dsimp [f09PrefixCfg, f09CfgOfTag]; rw [h21]; split; rfl; exact f09_bool_ite_true (hAll1 u) _ _)
  | final_step hn k hk =>
      refine f09CfgValid_allActive hn hbV hdV (fun u => by dsimp [f09PrefixCfg, f09CfgOfTag]; split <;> rfl)
        (fun u => by dsimp [f09PrefixCfg, f09CfgOfTag]; split <;> rfl)
        (by dsimp [f09PrefixCfg, f09CfgOfTag]; split <;> exact f09FirstOne_all_ones n hn)
        (by dsimp [f09PrefixCfg, f09CfgOfTag]; split <;> exact f09FirstOne_all_ones n hn)
        (fun u => by dsimp [f09PrefixCfg, f09CfgOfTag]; split <;> rfl)

/-! ## Section 5: Prefix-Cut Single-Switch Flattening, `switch_all`, Fixed Point, & `Ω(2^n)` Bound -/

/-- Canonical `cut`-th Even vertex (`0 .. 5 * n + 2`) in ascending priority order (`d, g < b < c < s < r < k`). -/
def f09CutNode (n cut : Nat) : F09Node n :=
  if h1 : cut < 2 * n then if cut % 2 = 0 then .d ⟨cut / 2, by omega⟩ else .g ⟨cut / 2, by omega⟩
  else if h2 : cut < 4 * n then .b ⟨cut - 2 * n, by omega⟩ else if h3 : cut = 4 * n then .c
  else if h4 : cut = 4 * n + 1 then .s else if h5 : cut = 4 * n + 2 then .r
  else if h6 : cut < 5 * n + 3 then .k ⟨cut - (4 * n + 3), by omega⟩ else .q

/-- Unified ownership and inverse-index specification for `f09CutNode n cut` (`cut < 5 * n + 3`). -/
theorem f09CutNode_props {n cut : Nat} (hcut : cut < 5 * n + 3) :
    f09NodeOwner (f09CutNode n cut) = false ∧ f09EvenIdx n (f09CutNode n cut) = cut := by
  dsimp only [f09CutNode]; repeat' (split <;> try exact ⟨rfl, by dsimp [f09EvenIdx]; omega⟩)

/-- Every `f09CutNode n cut` with `cut < 5 * n + 3` is owned by Even (`false`). -/
theorem f09CutNode_owner {n cut : Nat} (hcut : cut < 5 * n + 3) :
    f09NodeOwner (f09CutNode n cut) = false := (f09CutNode_props hcut).1

/-- Injectivity of `f09EvenIdx` into `f09CutNode n cut` for `cut < 5 * n + 3`. -/
theorem f09CutNode_of_evenIdx {n cut : Nat} (hcut : cut < 5 * n + 3) {x : F09Node n}
    (hidx : f09EvenIdx n x = cut) : x = f09CutNode n cut := by
  have heq : f09CutNode n (f09EvenIdx n x) = x := by
    cases x with
    | q | p | a _ | e _ | f _ | h _ => dsimp [f09EvenIdx] at hidx; omega
    | d j | g j | b j | k j =>
        have := j.isLt; dsimp [f09EvenIdx, f09CutNode]
        repeat' (first
          | rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          | rw [dite_eq_right_of_eq_false (eq_false (by omega))]
          | rw [f09_ite_pos (by omega)] | rw [f09_ite_neg (by omega)])
        exact congrArg _ (Fin.ext (by dsimp; omega))
    | c | s | r =>
        dsimp [f09EvenIdx, f09CutNode]
        repeat' (first
          | rw [dite_eq_left_of_eq_true (eq_true rfl)]
          | rw [dite_eq_right_of_eq_false (eq_false (by omega))])
  rw [← hidx, heq]

/-- Helper advancing a guarded function of a prefix cut across `cut → cut + 1` at `idx ≠ cut`. -/
theorem f09_cut_step_fn {α β : Type _} (idx cut : Nat) (hne : idx ≠ cut) (f : α → β) (a b : α) :
    f (if idx < cut + 1 then a else b) = f (if idx < cut then a else b) := by
  by_cases h : idx < cut; rw [f09_ite_pos (by omega : idx < cut + 1), f09_ite_pos h]
  rw [f09_ite_neg (by omega : ¬ (idx < cut + 1)), f09_ite_neg h]

/-- Helper evaluating a guarded function of a prefix cut at `idx = cut` before and after switching. -/
theorem f09_cut_hit_fn {α β : Type _} {idx cut : Nat} (heq : idx = cut) (f : α → β) (a b : α) :
    f (if idx < cut then a else b) = f b ∧ f (if idx < cut + 1 then a else b) = f a :=
  ⟨congrArg f (f09_ite_neg (by omega) a b), congrArg f (f09_ite_pos (by omega) a b)⟩

/-- Outside `f09Encode (f09CutNode n cut)`, `cut + 1` agrees with `cut`; at `f09CutNode n cut` it
switches from `cfg₁` to `cfg₂`. -/
theorem f09PrefixCfg_step_at {n : Nat} (cfg₁ cfg₂ : F09Cfg n) {cut : Nat} (hcut : cut < 5 * n + 3) :
    (∀ v : Fin (10 * n + 5), v ≠ f09Encode (f09CutNode n cut) →
      f09CfgToStrat (f09PrefixCfg cfg₁ cfg₂ (cut + 1)) v = f09CfgToStrat (f09PrefixCfg cfg₁ cfg₂ cut) v) ∧
    f09CfgToStrat (f09PrefixCfg cfg₁ cfg₂ cut) (f09Encode (f09CutNode n cut)) =
      f09Encode (f09CfgEvenNode cfg₁ (f09CutNode n cut)) ∧
    f09CfgToStrat (f09PrefixCfg cfg₁ cfg₂ (cut + 1)) (f09Encode (f09CutNode n cut)) =
      f09Encode (f09CfgEvenNode cfg₂ (f09CutNode n cut)) := by
  let fF : Option (Fin n) → F09Node n := fun z => match z with | none => .p | some m => .f m
  let fG : Option (Fin n) → F09Node n := fun z => match z with | none => .p | some u => .g u
  have hstep : ∀ x : F09Node n, x ≠ f09CutNode n cut →
      f09CfgEvenNode (f09PrefixCfg cfg₁ cfg₂ (cut + 1)) x = f09CfgEvenNode (f09PrefixCfg cfg₁ cfg₂ cut) x :=
        fun x hne => by
    have hidx : f09EvenIdx n x ≠ cut := fun h => hne (f09CutNode_of_evenIdx hcut h)
    cases x with
    | q | p | a _ | e _ | f _ | h _ => rfl
    | d j => dsimp only [f09EvenIdx, f09CfgEvenNode, f09PrefixCfg] at hidx ⊢
             exact f09_cut_step_fn (2 * j.val) cut hidx id _ _
    | b i => dsimp only [f09EvenIdx, f09CfgEvenNode, f09PrefixCfg] at hidx ⊢
             exact f09_cut_step_fn (2 * n + i.val) cut hidx id _ _
    | g j => dsimp only [f09EvenIdx, f09CfgEvenNode, f09PrefixCfg] at hidx ⊢
             exact f09_cut_step_fn (2 * j.val + 1) cut hidx
               (fun z : Bool => if z = true then F09Node.f j else .k j) _ _
    | c => dsimp only [f09EvenIdx, f09CfgEvenNode, f09PrefixCfg] at hidx ⊢
           exact f09_cut_step_fn (4 * n) cut hidx (fun z : Bool => if z = true then F09Node.s else .r) _ _
    | s => dsimp only [f09EvenIdx, f09CfgEvenNode, f09PrefixCfg] at hidx ⊢
           exact f09_cut_step_fn (4 * n + 1) cut hidx fF _ _
    | r => dsimp only [f09EvenIdx, f09CfgEvenNode, f09PrefixCfg] at hidx ⊢
           exact f09_cut_step_fn (4 * n + 2) cut hidx fG _ _
    | k j => dsimp only [f09EvenIdx, f09CfgEvenNode, f09PrefixCfg] at hidx ⊢
             exact f09_cut_step_fn (4 * n + 3 + j.val) cut hidx fG _ _
  have hAt : ∀ x : F09Node n, f09EvenIdx n x = cut →
      f09CfgEvenNode (f09PrefixCfg cfg₁ cfg₂ cut) x = f09CfgEvenNode cfg₁ x ∧
      f09CfgEvenNode (f09PrefixCfg cfg₁ cfg₂ (cut + 1)) x = f09CfgEvenNode cfg₂ x := fun x hx => by
    cases x with
    | q | p | a _ | e _ | f _ | h _ => dsimp [f09EvenIdx] at hx; omega
    | d j => dsimp only [f09EvenIdx] at hx; dsimp only [f09CfgEvenNode, f09PrefixCfg]; exact f09_cut_hit_fn hx id _ _
    | b i => dsimp only [f09EvenIdx] at hx; dsimp only [f09CfgEvenNode, f09PrefixCfg]; exact f09_cut_hit_fn hx id _ _
    | g j => dsimp only [f09EvenIdx] at hx; dsimp only [f09CfgEvenNode, f09PrefixCfg]
             exact f09_cut_hit_fn hx (fun z : Bool => if z = true then F09Node.f j else .k j) _ _
    | c => dsimp only [f09EvenIdx] at hx; dsimp only [f09CfgEvenNode, f09PrefixCfg]
           exact f09_cut_hit_fn hx (fun z : Bool => if z = true then F09Node.s else .r) _ _
    | s => dsimp only [f09EvenIdx] at hx; dsimp only [f09CfgEvenNode, f09PrefixCfg]; exact f09_cut_hit_fn hx fF _ _
    | r => dsimp only [f09EvenIdx] at hx; dsimp only [f09CfgEvenNode, f09PrefixCfg]; exact f09_cut_hit_fn hx fG _ _
    | k j => dsimp only [f09EvenIdx] at hx; dsimp only [f09CfgEvenNode, f09PrefixCfg]; exact f09_cut_hit_fn hx fG _ _
  have hcutIdx := (f09CutNode_props hcut).2
  refine ⟨fun v hv => by dsimp only [f09CfgToStrat]; congr 1;
                         exact hstep (f09Decode v) (fun h => hv (by rw [← h, f09Encode_decode])),
    by dsimp only [f09CfgToStrat]; rw [f09Decode_encode]; exact congrArg f09Encode (hAt _ hcutIdx).1,
    by dsimp only [f09CfgToStrat]; rw [f09Decode_encode]; exact congrArg f09Encode (hAt _ hcutIdx).2⟩

/-- When `cfg₁` and `cfg₂` agree at `f09CutNode n cut`, advancing `cut` leaves the strategy equal. -/
theorem f09PrefixCfg_step_noop {n : Nat} (cfg₁ cfg₂ : F09Cfg n) {cut : Nat} (hcut : cut < 5 * n + 3)
    (heq : f09CfgEvenNode cfg₁ (f09CutNode n cut) = f09CfgEvenNode cfg₂ (f09CutNode n cut)) :
    f09CfgToStrat (f09PrefixCfg cfg₁ cfg₂ (cut + 1)) = f09CfgToStrat (f09PrefixCfg cfg₁ cfg₂ cut) := by
  funext v; obtain ⟨hOut, h1, h2⟩ := f09PrefixCfg_step_at cfg₁ cfg₂ hcut
  by_cases hv : v = f09Encode (f09CutNode n cut); subst hv; rw [h2, h1, heq]; exact hOut v hv

/-- Shared upper-hit step reduction from `findBitFromAux n B (n - lo₀) lo₀` to `cfg.kNext u`. -/
theorem f09_upperHit_findBitFrom_step {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (B lo₀ : Nat) (hkB : ∀ w : Fin n, lo₀ ≤ w.val → cfg.kNext w = f09NextOne n B w) (u : Fin n)
    (hlo : lo₀ ≤ u.val) (hbuF : f09Bit B u.val = false) {r : Nat} (hr : 8 * n + 4 * u.val + 9 ≤ r) :
    f09UpperHit cfg (findBitFromAux n B (n - lo₀) lo₀) r = f09UpperHit cfg (cfg.kNext u) r := by
  have hkUp : ∀ a b : Fin n, cfg.kNext a = some b → a.val < b.val := fun a b h => (hv.kUp a b h).1
  rw [f09UpperHit_findBitFrom_ge9 hkUp B lo₀ (fun w hw _ => hkB w hw) u hbuF r hr
    (u.val + 1 - lo₀) lo₀ (u.val + 1) rfl (Nat.le_refl _) (by omega) (Nat.le_refl _), hkB u hlo]; rfl

/-- Unflipped `.g u` (`gOn u = false`, `f09Bit B u = false`) loses at `k_u` (`8*n + 4*u + 9`)
to any node matching `findBitFromAux n B (n - lo₀) lo₀` above `8 * n + 8`. -/
theorem f09_g_off_lt_start {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (B lo₀ : Nat) (hkB : ∀ w : Fin n, lo₀ ≤ w.val → cfg.kNext w = f09NextOne n B w) (y : F09Node n)
    (hyUp : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode y)).pathSet r =
        f09UpperHit cfg (findBitFromAux n B (n - lo₀) lo₀) r.val)
    (u : Fin n) (hlo : lo₀ ≤ u.val) (hbuF : f09Bit B u.val = false) (huGF : cfg.gOn u = false) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    vjLt (val (f09Encode (.g u))) (val (f09Encode y)) := by
  have huLt := u.isLt; obtain ⟨_, _, hkAll, _, _, _, _⟩ := f09_upperBand_spec hv
  have hyStep := fun {r : Nat} (hr : 8 * n + 4 * u.val + 9 ≤ r) =>
    f09_upperHit_findBitFrom_step hv B lo₀ hkB u hlo hbuF hr
  exact f09_vjLt_odd_diff hv (.g u) y ⟨8 * n + 4 * u.val + 9, by omega⟩ (fun r' hr' => by
      dsimp at hr'; rw [f09_step_even_val hv (x := .g u) rfl (by dsimp [f09NodePrioVal]; omega)];
      dsimp only [f09CfgEvenNode]
      rw [f09_bool_ite_false huGF, hkAll u r' (by omega), hyUp r' (by omega), decide_eq_false (by omega),
          Bool.false_or, (hyStep (by omega)).symm])
    (by dsimp; omega) (by rw [f09_step_even_val hv (x := .g u) rfl (by dsimp [f09NodePrioVal]; omega)]
                          dsimp only [f09CfgEvenNode];
                          rw [f09_bool_ite_false huGF, hkAll u _ (by dsimp; omega), decide_eq_true rfl, Bool.true_or])
    (by rw [hyUp _ (by dsimp; omega), hyStep (by dsimp; omega)]
        exact f09UpperHit_lt_false (fun a b h => (hv.kUp a b h).1) (u.val + 1) (by omega)
          (cfg.kNext u) _ (fun v hkv => by have := (hv.kUp u v hkv).1; omega) (by dsimp; omega))

/-- Inactive bit `u ≥ lo₀` (`f09Bit B u = false`, `eActive u = false`) loses at both `.f u` and `.g u`
to any node matching `findBitFromAux n B (n - lo₀) lo₀` above `8 * n + 8`. -/
theorem f09_inactive_lt_start_fg {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (B lo₀ : Nat) (hkB : ∀ w : Fin n, lo₀ ≤ w.val → cfg.kNext w = f09NextOne n B w) (y : F09Node n)
    (hyUp : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode y)).pathSet r =
        f09UpperHit cfg (findBitFromAux n B (n - lo₀) lo₀) r.val)
    (u : Fin n) (hlo : lo₀ ≤ u.val) (hbuF : f09Bit B u.val = false) (huAF : f09EActive cfg u = false) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    vjLt (val (f09Encode (.f u))) (val (f09Encode y)) ∧ vjLt (val (f09Encode (.g u))) (val (f09Encode y)) := by
  intro val; have huLt := u.isLt
  have hyStep := fun {r : Nat} (hr : 8 * n + 4 * u.val + 9 ≤ r) =>
    f09_upperHit_findBitFrom_step hv B lo₀ hkB u hlo hbuF hr
  have hyMiss : ∀ r : Nat, 8 * n + 4 * u.val + 9 ≤ r → r ≤ 8 * n + 4 * u.val + 12 →
      f09UpperHit cfg (findBitFromAux n B (n - lo₀) lo₀) r = false := fun r hr1 hr2 => by
    rw [hyStep hr1]; exact f09UpperHit_lt_false (fun a b h => (hv.kUp a b h).1) (u.val + 1)
      (by omega) (cfg.kNext u) r (fun v hkv => by have := (hv.kUp u v hkv).1; omega) (by omega)
  have hfAbove : ∀ r' : Fin (12 * n + 11), 8 * n + 4 * u.val + 11 < r'.val →
      (val (f09Encode (.f u))).pathSet r' = (val (f09Encode y)).pathSet r' := fun r' hr' => by
    rw [f09_f_to_d_of_inactive hv u huAF r' (by omega) (by omega), f09_d_inactive_upper hv u huAF r' (by omega),
        hyUp r' (by omega)]
    by_cases hgt : 8 * n + 4 * u.val + 12 < r'.val
    · rw [f09_ite_pos hgt, hyStep (by omega)]
    · rw [f09_ite_neg hgt]; exact (hyMiss r'.val (by omega) (by omega)).symm
  have hfHit : (val (f09Encode (.f u))).pathSet ⟨8 * n + 4 * u.val + 11, by omega⟩ = true :=
    f09_decide_hit hv (by intro h; cases h) rfl
  have hyMissAt : (val (f09Encode y)).pathSet ⟨8 * n + 4 * u.val + 11, by omega⟩ = false := by
    rw [hyUp _ (by dsimp; omega)]; exact hyMiss _ (by dsimp; omega) (by dsimp; omega)
  refine ⟨f09_vjLt_odd_diff hv (.f u) y ⟨8 * n + 4 * u.val + 11, by omega⟩ hfAbove (by dsimp; omega) hfHit hyMissAt, ?_⟩
  by_cases hg : cfg.gOn u = true
  · have hgf : ∀ r' : Fin (12 * n + 11), 8 * n + 4 * u.val + 11 ≤ r'.val →
        (val (f09Encode (.g u))).pathSet r' = (val (f09Encode (.f u))).pathSet r' := fun r' hr' => by
      dsimp only [val]; rw [f09_step_even_val hv (x := .g u) rfl (by dsimp [f09NodePrioVal]; omega)]
      dsimp only [f09CfgEvenNode]; rw [f09_bool_ite_true hg]
    exact f09_vjLt_odd_diff hv (.g u) y ⟨8 * n + 4 * u.val + 11, by omega⟩
      (fun r' hr' => by dsimp at hr'; exact (hgf r' (by omega)).trans (hfAbove r' hr')) (by dsimp; omega)
      ((hgf _ (Nat.le_refl _)).trans hfHit) hyMissAt
  · exact f09_g_off_lt_start hv B lo₀ hkB y hyUp u hlo hbuF (Bool.eq_false_iff.mpr hg)

/-- Active `.e j` strictly beats any node matching `f09UpperHit cfg tgt` above `8*n+8` that hits
`f j` (`8*n + 4*j + 11`) and `h j` (`8*n + 4*j + 12`) and agrees with `kNext j` above `h j`. -/
theorem f09_active_e_gt_upper {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (j : Fin n)
    (heA : f09EActive cfg j = true) (tgt : Option (Fin n)) (y : F09Node n)
    (hyUp : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode y)).pathSet r =
        f09UpperHit cfg tgt r.val)
    (htF : f09UpperHit cfg tgt (8 * n + 4 * j.val + 11) = true)
    (htH : f09UpperHit cfg tgt (8 * n + 4 * j.val + 12) = true)
    (htEq : ∀ r : Nat, 8 * n + 4 * j.val + 12 < r → f09UpperHit cfg tgt r = f09UpperHit cfg (cfg.kNext j) r) :
    let val := evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg)
    vjLt (val (f09Encode y)) (val (f09Encode (.e j))) := by
  intro val; have hjLt := j.isLt; obtain ⟨_, hkGt, hkAll, hhUp, _, _, _⟩ := f09_upperBand_spec hv
  have heStep : ∀ r : Fin (12 * n + 11), 4 * j.val + 5 ≤ r.val →
      (val (f09Encode (.e j))).pathSet r = (val (f09Encode (.h j))).pathSet r := fun r hr => by
    dsimp only [val]; rw [f09_step_odd_val hv (x := .e j) (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
    dsimp only [f09CfgOddNode]; rw [f09_bool_ite_true heA]
  refine f09_vjLt_odd_diff hv y (.e j) ⟨8 * n + 4 * j.val + 11, by omega⟩ (fun r' hr' => by
      dsimp at hr'; rw [hyUp r' (by omega), heStep r' (by omega), hhUp j r' (by omega)]
      by_cases hgt : 8 * n + 4 * j.val + 12 < r'.val
      · rw [decide_eq_false (by omega), Bool.false_or, hkGt j r' hgt, htEq r'.val hgt]
      · have heq : r'.val = 8 * n + 4 * j.val + 12 := by omega
        rw [decide_eq_true heq, Bool.true_or, heq, htH])
    (by dsimp; omega) (by rw [hyUp _ (by dsimp; omega)]; exact htF)
    (by rw [heStep _ (by dsimp; omega), hhUp j _ (by dsimp; omega), decide_eq_false (by dsimp; omega),
            Bool.false_or, hkAll j _ (by dsimp; omega), decide_eq_false (by dsimp; omega), Bool.false_or]
        exact f09UpperHit_lt_false (fun a b h => (hv.kUp a b h).1) (j.val + 1) (by omega)
          (cfg.kNext j) _ (fun v hkv => by have := (hv.kUp j v hkv).1; omega) (by dsimp; omega))

/-- Encoded valuation shorthand for symbolic node `x` under `(f09CfgToStrat cfg, f09BestOdd cfg)`. -/
abbrev f09Val {n : Nat} (cfg : F09Cfg n) (x : F09Node n) : VJVal (12 * n + 10) :=
  evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) (f09Encode x)

/-- For inactive `e j`, `.e j` matches `cfg.dTarget j` on all priorities `≥ 4 * n + 3`. -/
theorem f09_e_inactive_eq_above {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (j : Fin n) (heF : f09EActive cfg j = false) (r : Fin (12 * n + 11)) (hr : 4 * n + 3 ≤ r.val) :
    (f09Val cfg (.e j)).pathSet r = (f09Val cfg (cfg.dTarget j)).pathSet r := by
  have hj := j.isLt; dsimp only [f09Val]
  rw [f09_step_odd_val hv (x := .e j) (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
  dsimp only [f09CfgOddNode]; rw [f09_bool_ite_false heF]
  exact f09_step_even_val hv (x := .d j) rfl (by dsimp [f09NodePrioVal]; omega)

/-- Lifting an even-witnessed comparison `dTarget j < y` (`r₀ ≥ 4 * n + 3`) to inactive `.e j < y`. -/
theorem f09_vjLt_lift_e {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (j : Fin n) (heF : f09EActive cfg j = false) (y : F09Node n) (r₀ : Fin (12 * n + 11))
    (hr₀ : 4 * n + 3 ≤ r₀.val) (hpar : r₀.val % 2 = 0)
    (hagree : ∀ r' : Fin (12 * n + 11), r₀.val < r'.val →
      (f09Val cfg (cfg.dTarget j)).pathSet r' = (f09Val cfg y).pathSet r')
    (hdF : (f09Val cfg (cfg.dTarget j)).pathSet r₀ = false) (hyT : (f09Val cfg y).pathSet r₀ = true) :
    vjLt (f09Val cfg (.e j)) (f09Val cfg y) :=
  f09_vjLt_even_diff hv (.e j) y r₀
    (fun r' hr' => (f09_e_inactive_eq_above hv j heF r' (by omega)).trans (hagree r' hr'))
    hpar ((f09_e_inactive_eq_above hv j heF r₀ hr₀).trans hdF) hyT

/-- When `cToS = false`, `hbNoS`, and `f09EActive cfg m = false`, `.a i` misses priority `4 * m + 4`. -/
theorem f09_bca_misses_e {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (hcR : cfg.cToS = false) (hbNoS : ∀ t : Fin (2 * n), cfg.bTarget t ≠ .s)
    (m : Fin n) (hmAF : f09EActive cfg m = false) (i : Fin (2 * n)) :
    (f09Val cfg (.a i)).pathSet ⟨4 * m.val + 4, by have := m.isLt; omega⟩ = false := by
  let r₀ : Fin (12 * n + 11) := ⟨4 * m.val + 4, by have := m.isLt; omega⟩; have hmLt := m.isLt
  have hkAvoid : ∀ (d : Nat) (s : Option (Fin n)),
      (∀ u : Fin n, s = some u → cfg.gOn u = true ∧ f09EActive cfg u = true) →
      (match s with | none => 1 ≤ d | some u => n - u.val + 1 ≤ d) →
      (f09Val cfg (match s with | none => .p | some u => .g u)).pathSet r₀ = false := by
    intro d; induction d with
    | zero => intro s _ hd; cases s with | none => omega | some _ => dsimp at hd; omega
    | succ d ih =>
        intro s hs hd; cases s with
        | none =>
            rw [f09_step_odd_val hv (x := .p) (by intro h; cases h) rfl (by dsimp [f09NodePrioVal, r₀]; omega)]
            exact congrFun (f09Cfg_evalFun_spec hv).2.2.1 r₀
        | some u =>
            have huLt := u.isLt; have hne : u.val ≠ m.val := fun heq => by
              have hu := (hs u rfl).2; rw [Fin.ext heq] at hu; rw [hmAF] at hu; cases hu
            rw [f09_g_to_k_of_active hv u (hs u rfl).1 (hs u rfl).2 r₀ (by dsimp [r₀]; omega)
                (by dsimp [r₀]; omega) (by dsimp [r₀]; omega) (by dsimp [r₀]; omega),
                f09_step_even_val hv (x := .k u) rfl (by dsimp [f09NodePrioVal, r₀]; omega)]
            exact ih (cfg.kNext u) (fun v hkv => ⟨(hv.kUp u v hkv).2.1, (hv.kUp u v hkv).2.2⟩)
              (by dsimp at hd; cases hkv : cfg.kNext u with
                  | none => omega | some v => have := (hv.kUp u v hkv).1; have := v.isLt; omega)
  have hrF : (f09Val cfg .r).pathSet r₀ = false := by
    rw [f09_step_even_val hv (x := .r) rfl (by dsimp [f09NodePrioVal, r₀]; omega)]
    exact hkAvoid (n + 1) cfg.rTarget hv.rAct
      (by cases h : cfg.rTarget with | none => omega | some u => have := u.isLt; omega)
  have hcF : (f09Val cfg .c).pathSet r₀ = false := by
    rw [f09_step_even_val hv (x := .c) rfl (by dsimp [f09NodePrioVal, r₀]; omega)]
    dsimp only [f09CfgEvenNode]; rw [f09_bool_ite_false hcR]; exact hrF
  have hbAux : ∀ (k : Nat) (t : Fin (2 * n)), t.val ≤ k → (f09Val cfg (.b t)).pathSet r₀ = false := by
    intro k; induction k with
    | zero =>
        intro t _; have := t.isLt
        rw [f09_step_even_val hv (x := .b t) rfl (by dsimp [f09NodePrioVal, r₀]; omega)]; dsimp only [f09CfgEvenNode]
        rcases hv.bValid t with h | h | ⟨_, h⟩ | ⟨_, _, _⟩
        · rw [h]; exact hrF
        · exact False.elim (hbNoS t h)
        · rw [h]; exact hcF
        · omega
    | succ k ih =>
        intro t _; have := t.isLt
        rw [f09_step_even_val hv (x := .b t) rfl (by dsimp [f09NodePrioVal, r₀]; omega)]; dsimp only [f09CfgEvenNode]
        rcases hv.bValid t with h | h | ⟨_, h⟩ | ⟨t', _, h⟩
        · rw [h]; exact hrF
        · exact False.elim (hbNoS t h)
        · rw [h]; exact hcF
        · rw [h]; exact ih t' (by omega)
  rw [f09_step_odd_val hv (x := .a i) (by intro h; cases h) rfl (by have := i.isLt; dsimp [f09NodePrioVal, r₀]; omega)]
  exact hbAux (2 * n) i (Nat.le_of_lt i.isLt)

/-- Exit-`s` optimality (`cToS = true`, `hbSR`): `.r` beats `.s`, `.c`, `.b i`, `.a i`, and inactive `.e j`. -/
theorem f09_bca_exitS_lt_r {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (hcS : cfg.cToS = true) (hbSR : ∀ i : Fin (2 * n), cfg.bTarget i = .s ∨ cfg.bTarget i = f09BPred i)
    (heqSR : ∀ r : Nat, 8 * n + 8 < r → f09UpperHit cfg cfg.sTarget r = f09UpperHit cfg cfg.rTarget r) :
    vjLt (f09Val cfg .s) (f09Val cfg .r) ∧ vjLt (f09Val cfg .c) (f09Val cfg .r) ∧
    (∀ i : Fin (2 * n), vjLt (f09Val cfg (.b i)) (f09Val cfg .r)) ∧
    (∀ i : Fin (2 * n), vjLt (f09Val cfg (.a i)) (f09Val cfg .r)) ∧ (∀ j : Fin n, f09EActive cfg j = false →
      (cfg.dTarget j = .s ∨ ∃ t : Fin (2 * n), cfg.dTarget j = .a t) →
      vjLt (f09Val cfg (.e j)) (f09Val cfg .r)) := by
  obtain ⟨_, _, _, _, _, hsUp, hrUp⟩ := f09_upperBand_spec hv; obtain ⟨_, _, _, hsMid, hrMid⟩ :=
    f09_midBand_upperReach_false hv
  obtain ⟨hcEq, hbEq, haEq⟩ := f09_bca_exitS_spec hv hcS hbSR; let r₀ : Fin (12 * n + 11) := ⟨8 * n + 8, by omega⟩
  have hAg : ∀ r' : Fin (12 * n + 11), r₀.val < r'.val → (f09Val cfg .s).pathSet r' = (f09Val cfg .r).pathSet r' :=
    fun r' hr' => by dsimp [r₀] at hr'; rw [hsUp r' (by omega), hrUp r' (by omega), heqSR r'.val hr']
  have hsF : (f09Val cfg .s).pathSet r₀ = false := by
    rw [hsMid r₀ (by dsimp [r₀]; omega) (by dsimp [r₀]; omega)]; exact decide_eq_false (by dsimp [r₀]; omega)
  have hrT : (f09Val cfg .r).pathSet r₀ = true := by
    rw [hrMid r₀ (by dsimp [r₀]; omega) (by dsimp [r₀]; omega)]; exact decide_eq_true rfl
  have hLtR : ∀ x : F09Node n, (∀ r' : Fin (12 * n + 11), 8 * n + 7 ≤ r'.val →
      (f09Val cfg x).pathSet r' = (f09Val cfg .s).pathSet r') → vjLt (f09Val cfg x) (f09Val cfg .r) := fun x hx =>
    f09_vjLt_even_diff hv x .r r₀ (fun r' hr' => (hx r' (by dsimp [r₀] at hr'; omega)).trans (hAg r' hr'))
      (by dsimp [r₀]; omega) ((hx r₀ (by dsimp [r₀]; omega)).trans hsF) hrT
  refine ⟨f09_r_gt_s_of_upper_eq hv heqSR, hLtR .c hcEq, fun i => hLtR (.b i) (hbEq i),
    fun i => hLtR (.a i) (haEq i), fun j hjF hdj => f09_vjLt_lift_e hv j hjF .r r₀ (by dsimp [r₀]; omega)
      (by dsimp [r₀]; omega) (fun r' hr' => by
        rcases hdj with h | ⟨t, h⟩; exact h ▸ hAg r' hr'
        rw [h]; exact (haEq t r' (by dsimp [r₀] at hr'; omega)).trans (hAg r' hr'))
      (by rcases hdj with h | ⟨t, h⟩; exact h ▸ hsF; rw [h]; exact (haEq t r₀ (by dsimp [r₀]; omega)).trans hsF) hrT⟩

/-- Walk-`b` regime (`cToS = false`, threshold `K`): pairwise order among `.r`, `.b` preds, `.a`, and inactive `.e`. -/
theorem f09_walkB_order {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (hcR : cfg.cToS = false) (K : Nat)
    (hbLt : ∀ i : Fin (2 * n), i.val < K → cfg.bTarget i = f09BPred i)
    (hbGe : ∀ i : Fin (2 * n), K ≤ i.val → cfg.bTarget i = .r) :
    (∀ i : Fin (2 * n), i.val ≤ K → vjLt (f09Val cfg .r) (f09Val cfg (f09BPred i))) ∧
    (∀ i : Fin (2 * n), K < i.val → vjLt (f09Val cfg (f09BPred i)) (f09Val cfg .r)) ∧
    (∀ t : Fin (2 * n), vjLt (f09Val cfg .r) (f09Val cfg (.a t))) ∧
    (∀ t₁ t₂ : Fin (2 * n), K ≤ t₁.val → t₁.val < t₂.val → vjLt (f09Val cfg (.a t₁)) (f09Val cfg (.a t₂))) ∧
    (∀ t₁ t₂ : Fin (2 * n), t₁.val < t₂.val → t₂.val < K → vjLt (f09Val cfg (.a t₁)) (f09Val cfg (.a t₂))) ∧
    (∀ t₁ t₂ : Fin (2 * n), t₁.val < K → K ≤ t₂.val → vjLt (f09Val cfg (.a t₂)) (f09Val cfg (.a t₁))) ∧
    (∀ (j : Fin n) (t₀ : Fin (2 * n)), (K = 0 ∨ t₀.val < K) → f09EActive cfg j = false →
      (cfg.dTarget j = .r ∨ ∃ t : Fin (2 * n), cfg.dTarget j = .a t ∧ (t.val < t₀.val ∨ (t₀.val < K ∧ K ≤ t.val))) →
      vjLt (f09Val cfg (.e j)) (f09Val cfg (.a t₀))) := by
  have hbNoS : ∀ i : Fin (2 * n), cfg.bTarget i ≠ .s := fun i => by
    by_cases h : i.val < K; exact (hbLt i h).symm ▸ f09BPred_ne_s i
    rw [hbGe i (Nat.not_lt.mp h)]; intro h0; cases h0
  obtain ⟨_, _, _, _, hrMid⟩ := f09_midBand_upperReach_false hv
  obtain ⟨_, hcAt, hbLo, hbHi, haStep, haHit⟩ := f09_walkB_bca_spec hv hcR K hbLt hbGe
  obtain ⟨hcR_up, _, _, _⟩ := f09_bca_exitR_spec hv hcR hbNoS
  have hcGtR : ∀ x : F09Node n, (∀ r : Fin (12 * n + 11), 8 * n + 4 ≤ r.val →
      (f09Val cfg x).pathSet r = (f09Val cfg .c).pathSet r) → vjLt (f09Val cfg .r) (f09Val cfg x) := fun x hx =>
    f09_vjLt_even_diff hv .r x ⟨8 * n + 4, by omega⟩ (fun r' hr' => by dsimp at hr';
                                                                       rw [hx r' (by omega), hcR_up r' (by omega)])
      (by dsimp; omega) (by rw [hrMid _ (by dsimp; omega) (by dsimp; omega)]; exact decide_eq_false (by dsimp; omega))
      (by rw [hx _ (by dsimp; omega)]; exact hcAt)
  have haC : ∀ t : Fin (2 * n), t.val < K → ∀ r : Fin (12 * n + 11), 8 * n + 4 ≤ r.val →
      (f09Val cfg (.a t)).pathSet r = (f09Val cfg .c).pathSet r := fun t ht r hr => by
    have := t.isLt; rw [haStep t r (by omega), (hbLo t ht).1 r hr]
  have haGeR : ∀ t : Fin (2 * n), K ≤ t.val → ∀ r' : Fin (12 * n + 11), 4 * n + 2 * t.val + 5 ≤ r'.val →
      (f09Val cfg (.a t)).pathSet r' = (f09Val cfg .r).pathSet r' := fun t ht r' hr' => by
    have := t.isLt; rw [haStep t r' hr', hbHi t ht r' (by omega)]
  have haLoFn : ∀ t : Fin (2 * n), t.val < K → ∀ r' : Fin (12 * n + 11), 4 * n + 2 * t.val + 5 ≤ r'.val →
      (f09Val cfg (.a t)).pathSet r' = if r'.val < 8 * n + 4 then false else (f09Val cfg .c).pathSet r' :=
        fun t ht r' hr' => by
    rw [haStep t r' hr']; by_cases h : r'.val < 8 * n + 4
    · rw [f09_ite_pos h]; exact (hbLo t ht).2 r' (by omega) h
    · rw [f09_ite_neg h]; exact (hbLo t ht).1 r' (Nat.not_lt.mp h)
  have hOrderWit : ∀ t₁ t₂ : Fin (2 * n), t₁.val < t₂.val → (K ≤ t₁.val ∨ t₂.val < K) →
      let r₀ : Fin (12 * n + 11) := ⟨4 * n + 2 * t₂.val + 4, by have := t₂.isLt; omega⟩
      (∀ r' : Fin (12 * n + 11), r₀.val < r'.val → (f09Val cfg (.a t₁)).pathSet r' = (f09Val cfg (.a t₂)).pathSet r') ∧
      (f09Val cfg (.a t₁)).pathSet r₀ = false ∧ (f09Val cfg (.a t₂)).pathSet r₀ = true := by
    intro t₁ t₂ ht₁₂ hSame r₀; have := t₁.isLt; have := t₂.isLt
    rcases hSame with ht₁ | ht₂
    · exact ⟨fun r' hr' => by dsimp [r₀] at hr'; rw [haGeR t₁ ht₁ r' (by omega), haGeR t₂ (by omega) r' hr'],
        by rw [haGeR t₁ ht₁ r₀ (by dsimp [r₀]; omega), hrMid r₀ (by dsimp [r₀]; omega) (by dsimp [r₀]; omega)]
           exact decide_eq_false (by dsimp [r₀]; omega), haHit t₂⟩
    · exact ⟨fun r' hr' => by dsimp [r₀] at hr'; rw [haLoFn t₁ (by omega) r' (by omega), haLoFn t₂ ht₂ r' hr'],
        by rw [haLoFn t₁ (by omega) r₀ (by dsimp [r₀]; omega), f09_ite_pos (by dsimp [r₀]; omega)], haHit t₂⟩
  have hCrossWit : ∀ t₁ t₂ : Fin (2 * n), t₁.val < K → K ≤ t₂.val → (∀ r' : Fin (12 * n + 11), 8 * n + 4 < r'.val →
        (f09Val cfg (.a t₂)).pathSet r' = (f09Val cfg (.a t₁)).pathSet r') ∧
      (f09Val cfg (.a t₂)).pathSet ⟨8 * n + 4, by omega⟩ = false ∧
      (f09Val cfg (.a t₁)).pathSet ⟨8 * n + 4, by omega⟩ = true := fun t₁ t₂ h1 h2 =>
    ⟨fun r' hr' => by rw [haGeR t₂ h2 r' (by have := t₂.isLt; omega), haC t₁ h1 r' (by omega), hcR_up r' (by omega)],
     by rw [haGeR t₂ h2 _ (by have := t₂.isLt; dsimp; omega), hrMid _ (by dsimp; omega) (by dsimp; omega)]
        exact decide_eq_false (by dsimp; omega), by rw [haC t₁ h1 _ (by dsimp; omega)]; exact hcAt⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun t => ?_,
    fun t₁ t₂ h1 h12 => let h := hOrderWit t₁ t₂ h12 (Or.inl h1);
    f09_vjLt_even_diff hv (.a t₁) (.a t₂) _ h.1 (by dsimp; omega) h.2.1 h.2.2,
    fun t₁ t₂ h12 h2 => let h := hOrderWit t₁ t₂ h12 (Or.inr h2);
    f09_vjLt_even_diff hv (.a t₁) (.a t₂) _ h.1 (by dsimp; omega) h.2.1 h.2.2,
    fun t₁ t₂ h1 h2 => let h := hCrossWit t₁ t₂ h1 h2;
    f09_vjLt_even_diff hv (.a t₂) (.a t₁) _ h.1 (by dsimp; omega) h.2.1 h.2.2,
    fun j t₀ hk0 hjF hdj => ?_⟩
  · by_cases hi0 : i.val = 0
    · rw [f09BPred_zero i hi0]; exact hcGtR .c (fun _ _ => rfl)
    · rw [f09BPred_succ i hi0]; exact hcGtR _ (fun r hr => (hbLo ⟨i.val - 1, by omega⟩ (by dsimp; omega)).1 r hr)
  · have hi0 : i.val ≠ 0 := by omega
    rw [f09BPred_succ i hi0]; let i' : Fin (2 * n) := ⟨i.val - 1, by omega⟩
    exact f09_vjLt_odd_diff hv (.b i') .r ⟨4 * n + 2 * i'.val + 3, by have := i'.isLt; omega⟩
      (fun r' hr' => by dsimp at hr'; exact hbHi i' (by dsimp [i']; omega) r' (by omega))
      (by dsimp; omega) (f09_decide_hit hv (by intro h; cases h) rfl)
      (by rw [hrMid _ (by dsimp; omega) (by dsimp; omega)]; exact decide_eq_false (by dsimp; omega))
  · by_cases ht : t.val < K
    · exact hcGtR (.a t) (haC t ht)
    · have := t.isLt; exact f09_vjLt_even_diff hv .r (.a t) ⟨4 * n + 2 * t.val + 4, by omega⟩
        (fun r' hr' => by dsimp at hr'; rw [haGeR t (Nat.not_lt.mp ht) r' hr'])
        (by dsimp; omega)
        (by rw [hrMid _ (by dsimp; omega) (by dsimp; omega)]; exact decide_eq_false (by dsimp; omega))
        (haHit t)
  · have := t₀.isLt; let r₈ : Fin (12 * n + 11) := ⟨8 * n + 4, by omega⟩
    let rₜ : Fin (12 * n + 11) := ⟨4 * n + 2 * t₀.val + 4, by omega⟩
    rcases hdj with hd | ⟨t, hd, ht⟩
    · by_cases hK : t₀.val < K
      · exact f09_vjLt_lift_e hv j hjF (.a t₀) r₈ (by dsimp [r₈]; omega) (by dsimp [r₈]; omega)
          (fun r' hr' => by dsimp [r₈] at hr'; rw [hd, haC t₀ hK r' (by omega), hcR_up r' (by omega)])
          (by rw [hd, hrMid _ (by dsimp [r₈]; omega) (by dsimp [r₈]; omega)]; exact decide_eq_false (by dsimp [r₈];
                                                                                                        omega))
          (by rw [haC t₀ hK _ (by dsimp [r₈]; omega)]; exact hcAt)
      · have hK0 : K = 0 := by cases hk0 with | inl h => exact h | inr h => omega
        subst hK0; exact f09_vjLt_lift_e hv j hjF (.a t₀) rₜ (by dsimp [rₜ]; omega) (by dsimp [rₜ]; omega)
          (fun r' hr' => by dsimp [rₜ] at hr'; rw [hd, haGeR t₀ (Nat.zero_le _) r' hr'])
          (by rw [hd, hrMid _ (by dsimp [rₜ]; omega) (by dsimp [rₜ]; omega)]; exact decide_eq_false (by dsimp [rₜ];
                                                                                                        omega))
          (haHit t₀)
    · rcases ht with htt | ⟨ht0K, hKt⟩
      · have hSame : K ≤ t.val ∨ t₀.val < K := by
          by_cases ht0 : t₀.val < K; exact Or.inr ht0
          have : K = 0 := by cases hk0 with | inl h => exact h | inr h => omega
          exact Or.inl (by omega)
        have h := hOrderWit t t₀ htt hSame; exact f09_vjLt_lift_e hv j hjF (.a t₀) rₜ (by dsimp [rₜ]; omega)
          (by dsimp [rₜ]; omega) (fun r' hr' => hd ▸ h.1 r' hr') (hd ▸ h.2.1) h.2.2
      · have h := hCrossWit t₀ t ht0K hKt; exact f09_vjLt_lift_e hv j hjF (.a t₀) r₈ (by dsimp [r₈]; omega)
          (by dsimp [r₈]; omega) (fun r' hr' => hd ▸ h.1 r' hr') (hd ▸ h.2.1) h.2.2

/-- Collect-`s` regime (`sTarget = some m`, `rTarget = f09FirstOne n B`, `cToS = false`): `.s` beats
`.r`, `.c`, `.a t`, active `.e j` (`j < m`), and inactive `.e j`. -/
theorem f09_collect_s_lt {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (B : Nat) (m : Fin n) (hsT : cfg.sTarget = some m) (hmF : f09Bit B m.val = false)
    (hlo : ∀ u : Fin n, u.val < m.val → f09Bit B u.val = true)
    (hkB : ∀ u : Fin n, cfg.kNext u = f09NextOne n B u) (hrB : cfg.rTarget = f09FirstOne n B)
    (hcR : cfg.cToS = false) (hbNoS : ∀ t : Fin (2 * n), cfg.bTarget t ≠ .s) :
    vjLt (f09Val cfg .r) (f09Val cfg .s) ∧ vjLt (f09Val cfg .c) (f09Val cfg .s) ∧
    (∀ t : Fin (2 * n), vjLt (f09Val cfg (.a t)) (f09Val cfg .s)) ∧
    (∀ j : Fin n, j.val < m.val → f09EActive cfg j = true → vjLt (f09Val cfg (.e j)) (f09Val cfg .s)) ∧
    (∀ j : Fin n, f09EActive cfg j = false → (cfg.dTarget j = .r ∨ ∃ t : Fin (2 * n), cfg.dTarget j = .a t) →
      vjLt (f09Val cfg (.e j)) (f09Val cfg .s)) := by
  have hmLt := m.isLt; obtain ⟨_, hkGt, _, hhUp, _, hsUp, hrUp⟩ := f09_upperBand_spec hv
  have hkUp : ∀ a b : Fin n, cfg.kNext a = some b → a.val < b.val := fun a b h => (hv.kUp a b h).1
  let r₀ : Fin (12 * n + 11) := ⟨8 * n + 4 * m.val + 12, by omega⟩
  have hrun : ∀ k ≤ m.val, ∀ r : Nat, r₀.val ≤ r →
      f09UpperHit cfg (findBitFromAux n B (n - k) k) r = f09UpperHit cfg (f09NextOne n B m) r := fun k hk r hr =>
    f09UpperHit_run_to_m hkUp B k m hmF (fun u _ hu => hlo ⟨u, by omega⟩ hu)
      (fun u _ _ => hkB u) r (by dsimp [r₀] at hr; omega) (m.val - k) k rfl (Nat.le_refl _) hk
  have hsEq : ∀ r : Nat, r₀.val < r → f09UpperHit cfg cfg.sTarget r = f09UpperHit cfg (f09NextOne n B m) r :=
    fun r hr => by rw [hsT, f09UpperHit_step_above hv m r (by dsimp [r₀] at hr; exact hr), hkB m]
  have hsAt : f09UpperHit cfg cfg.sTarget r₀.val = true := by rw [hsT]; dsimp [f09UpperHit, upperFromAux, r₀]; simp
  have hTailF : f09UpperHit cfg (f09NextOne n B m) r₀.val = false := f09UpperHit_lt_false hkUp (m.val + 1)
    (by omega) (f09NextOne n B m) _ (fun v hkv => by have := (f09NextOne_spec hkv).1; omega) (by dsimp [r₀]; omega)
  have hrAg : ∀ r' : Fin (12 * n + 11), r₀.val < r'.val →
      (f09Val cfg .r).pathSet r' = (f09Val cfg .s).pathSet r' := fun r' hr' => by
    dsimp [r₀] at hr'; rw [hrUp r' (by omega), hsUp r' (by omega), hsEq r'.val hr', hrB]
    exact hrun 0 (Nat.zero_le _) r'.val (by dsimp [r₀]; omega)
  have hrF : (f09Val cfg .r).pathSet r₀ = false := by
    rw [hrUp r₀ (by dsimp [r₀]; omega), hrB]
    rw [show f09FirstOne n B = findBitFromAux n B (n - 0) 0 by rfl, hrun 0 (Nat.zero_le _) r₀.val (Nat.le_refl _)]
    exact hTailF
  have hsTVal : (f09Val cfg .s).pathSet r₀ = true := by rw [hsUp r₀ (by dsimp [r₀]; omega)]; exact hsAt
  obtain ⟨hcR_up, _, haR_up, _⟩ := f09_bca_exitR_spec hv hcR hbNoS
  have hLtS : ∀ x : F09Node n, (∀ r' : Fin (12 * n + 11), r₀.val ≤ r'.val →
      (f09Val cfg x).pathSet r' = (f09Val cfg .r).pathSet r') → vjLt (f09Val cfg x) (f09Val cfg .s) := fun x hx =>
    f09_vjLt_even_diff hv x .s r₀ (fun r' hr' => (hx r' (Nat.le_of_lt hr')).trans (hrAg r' hr'))
      (by dsimp [r₀]; omega) ((hx r₀ (Nat.le_refl _)).trans hrF) hsTVal
  refine ⟨hLtS .r (fun _ _ => rfl), hLtS .c (fun r' hr' => hcR_up r' (by dsimp [r₀] at hr'; omega)),
    fun t => hLtS (.a t) (fun r' hr' => haR_up t r' (by dsimp [r₀] at hr'; omega)), fun j hjm hjA => ?_,
    fun j hjF hdj => f09_vjLt_lift_e hv j hjF .s r₀ (by dsimp [r₀]; omega) (by dsimp [r₀]; omega)
      (fun r' hr' => by rcases hdj with h | ⟨t, h⟩; exact h ▸ hrAg r' hr'
                        rw [h]; exact (haR_up t r' (by dsimp [r₀] at hr'; omega)).trans (hrAg r' hr'))
      (by rcases hdj with h | ⟨t, h⟩; exact h ▸ hrF; rw [h]; exact (haR_up t r₀ (by dsimp [r₀]; omega)).trans hrF)
      hsTVal⟩
  have heEq : ∀ r' : Fin (12 * n + 11), r₀.val ≤ r'.val →
      (f09Val cfg (.e j)).pathSet r' = f09UpperHit cfg (f09NextOne n B m) r'.val := fun r' hr' => by
    have hjLt := j.isLt; dsimp [r₀] at hr'
    rw [f09_step_odd_val hv (x := .e j) (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
    dsimp only [f09CfgOddNode]; rw [f09_bool_ite_true hjA, hhUp j r' (by omega), decide_eq_false (by omega),
      Bool.false_or, hkGt j r' (by omega), hkB j]; exact hrun (j.val + 1) hjm r'.val (by dsimp [r₀]; exact hr')
  exact f09_vjLt_even_diff hv (.e j) .s r₀
    (fun r' hr' => by rw [heEq r' (Nat.le_of_lt hr'), hsUp r' (by dsimp [r₀] at hr'; omega), hsEq r'.val hr'])
    (by dsimp [r₀]; omega) ((heEq r₀ (Nat.le_refl _)).trans hTailF) hsTVal

/-- Verifies `f09UpperHit` reachability hypotheses for bit `j` from `some m₀` (`m₀ ≤ j`, `m₀ = j ∨ bit B j`). -/
theorem f09_upperHit_reach_bit {n : Nat} {cfg : F09Cfg n}
    (hkUp : ∀ a b : Fin n, cfg.kNext a = some b → a.val < b.val) (B : Nat) (m₀ j : Fin n)
    (hmj : m₀.val ≤ j.val) (hmK : cfg.kNext m₀ = f09NextOne n B m₀)
    (hkB : ∀ u : Fin n, m₀.val < u.val → f09Bit B u.val = true → cfg.kNext u = f09NextOne n B u)
    (hjB : m₀ = j ∨ f09Bit B j.val = true) (hjK : cfg.kNext j = f09NextOne n B j) :
    f09UpperHit cfg (some m₀) (8 * n + 4 * j.val + 11) = true ∧
    f09UpperHit cfg (some m₀) (8 * n + 4 * j.val + 12) = true ∧
    ∀ r : Nat, 8 * n + 4 * j.val + 12 < r → f09UpperHit cfg (some m₀) r = f09UpperHit cfg (cfg.kNext j) r := by
  have hw : j = m₀ ∨ (m₀.val < j.val ∧ f09Bit B j.val = true) := by
    by_cases h : m₀.val = j.val; exact Or.inl (Fin.ext h.symm)
    rcases hjB with rfl | hb; exact False.elim (h rfl); exact Or.inr ⟨by omega, hb⟩
  refine ⟨f09UpperHit_visits_node hkUp B m₀ hmK hkB j hw 11 (Or.inr (Or.inl rfl)),
    f09UpperHit_visits_bit hkUp B m₀ hmK hkB j hw, fun r hr => ?_⟩
  by_cases heq : m₀.val = j.val
  · rw [Fin.ext heq]; exact f09UpperHit_step_above_kUp hkUp j r hr
  · have hmx := (maxUpperBit_spec B m₀.val (j.val + 1) (by omega)).2.1
    rw [f09UpperHit_from_m_eq_hi hkUp B m₀ hmK hkB (j.val + 1) (by omega) (by have := j.isLt; omega) r (by omega),
        hjK]; rfl

/-- Active `.e j` (`dTarget j = .e j`) beats `.s`, `.r`, and every `.a t` when `sTarget` and `rTarget`
hit `f j` and `h j` and match `kNext j` above `h j`. -/
theorem f09_active_e_beats_sra {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (j : Fin n)
    (hdj : cfg.dTarget j = .e j)
    (hsHit : f09UpperHit cfg cfg.sTarget (8 * n + 4 * j.val + 11) = true ∧
      f09UpperHit cfg cfg.sTarget (8 * n + 4 * j.val + 12) = true ∧
      ∀ r : Nat, 8 * n + 4 * j.val + 12 < r → f09UpperHit cfg cfg.sTarget r = f09UpperHit cfg (cfg.kNext j) r)
    (hrHit : f09UpperHit cfg cfg.rTarget (8 * n + 4 * j.val + 11) = true ∧
      f09UpperHit cfg cfg.rTarget (8 * n + 4 * j.val + 12) = true ∧
      ∀ r : Nat, 8 * n + 4 * j.val + 12 < r → f09UpperHit cfg cfg.rTarget r = f09UpperHit cfg (cfg.kNext j) r)
    (hExit : (cfg.cToS = false ∧ ∀ t : Fin (2 * n), cfg.bTarget t ≠ .s) ∨
      (cfg.cToS = true ∧ ∀ t : Fin (2 * n), cfg.bTarget t = .s ∨ cfg.bTarget t = f09BPred t)) :
    vjLt (f09Val cfg .s) (f09Val cfg (.e j)) ∧ vjLt (f09Val cfg .r) (f09Val cfg (.e j)) ∧
    ∀ t : Fin (2 * n), vjLt (f09Val cfg (.a t)) (f09Val cfg (.e j)) := by
  have hjA : f09EActive cfg j = true := by dsimp [f09EActive]; rw [hdj]; exact decide_eq_true rfl
  obtain ⟨_, _, _, _, _, hsUp, hrUp⟩ := f09_upperBand_spec hv
  refine ⟨f09_active_e_gt_upper hv j hjA cfg.sTarget .s hsUp hsHit.1 hsHit.2.1 hsHit.2.2,
    f09_active_e_gt_upper hv j hjA cfg.rTarget .r hrUp hrHit.1 hrHit.2.1 hrHit.2.2, fun t => ?_⟩
  rcases hExit with ⟨hcR, hbNoS⟩ | ⟨hcS, hbSR⟩
  · exact f09_active_e_gt_upper hv j hjA cfg.rTarget (.a t)
      ((f09_bca_exitR_spec hv hcR hbNoS).2.2.2 t) hrHit.1 hrHit.2.1 hrHit.2.2
  · exact f09_active_e_gt_upper hv j hjA cfg.sTarget (.a t)
      (fun r hr => ((f09_bca_exitS_spec hv hcS hbSR).2.2 t r (by omega)).trans (hsUp r hr))
      hsHit.1 hsHit.2.1 hsHit.2.2

/-- Upper-band optimality when all bits `≥ lo₀` are inactive (`none` beats `.f u` and `.g u`). -/
theorem f09_upper_none_opt {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (B lo₀ : Nat) (hkB : ∀ w : Fin n, lo₀ ≤ w.val → cfg.kNext w = f09NextOne n B w)
    (hFalse : ∀ w : Fin n, lo₀ ≤ w.val → f09Bit B w.val = false ∧ f09EActive cfg w = false) :
    ∀ u : Fin n, lo₀ ≤ u.val → vjLt (f09Val cfg (.f u)) (f09Val cfg .p) ∧ vjLt (f09Val cfg (.g u)) (f09Val cfg .p) := by
  have hNone : findBitFromAux n B (n - lo₀) lo₀ = none :=
    findBitFromAux_eq_none_of n B (n - lo₀) lo₀ (fun w hw1 hw2 => (hFalse ⟨w, hw2⟩ hw1).1)
  exact fun u hu => f09_inactive_lt_start_fg hv B lo₀ hkB .p
    (fun r hr => by rw [(f09_upperBand_spec hv).1 r hr, hNone]) u hu (hFalse u hu).1 (hFalse u hu).2

/-- Unified upper-band optimality for active `m ≥ lo₀` (`.f m` / `.g m` beat `.p` and all `u ≥ lo₀, u ≠ m`). -/
theorem f09_upper_some_opt {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg)
    (B lo₀ : Nat) (m : Fin n) (_hmLt : lo₀ ≤ m.val) (hmA : f09EActive cfg m = true)
    (hmK : cfg.kNext m = f09NextOne n B m)
    (hkB : ∀ u : Fin n, m.val < u.val → f09Bit B u.val = true → cfg.kNext u = f09NextOne n B u)
    (hLt : ∀ u : Fin n, lo₀ ≤ u.val → u.val < m.val →
      (findBitFromAux n B (n - lo₀) lo₀ = some m ∧ f09Bit B u.val = false ∧
        f09EActive cfg u = false ∧ cfg.kNext u = f09NextOne n B u) ∨
      (f09Bit B u.val = true ∧ f09EActive cfg u = true ∧
        f09UpperHit cfg (cfg.kNext u) (8 * n + 4 * m.val + 12) = false ∧
        (∀ r : Nat, 8 * n + 4 * m.val + 12 < r → f09UpperHit cfg (cfg.kNext u) r = f09UpperHit cfg (cfg.kNext m) r) ∧
        (cfg.gOn m = true → cfg.gOn u = true)))
    (hActGt : ∀ u : Fin n, m.val < u.val → f09Bit B u.val = true → f09EActive cfg u = true ∧ cfg.gOn u = true)
    (hInGt : ∀ u : Fin n, m.val < u.val → f09Bit B u.val = false →
      f09EActive cfg u = false ∧ cfg.kNext u = f09NextOne n B u ∧ cfg.gOn u = false) :
    vjLt (f09Val cfg .p) (f09Val cfg (.f m)) ∧ (cfg.gOn m = true → vjLt (f09Val cfg .p) (f09Val cfg (.g m))) ∧
    ∀ u : Fin n, lo₀ ≤ u.val → u ≠ m → vjLt (f09Val cfg (.f u)) (f09Val cfg (.f m)) ∧
        (cfg.gOn m = true → vjLt (f09Val cfg (.g u)) (f09Val cfg (.g m))) := by
  obtain ⟨hpF, hpG, hSkip, hHi⟩ := f09_upperBest_gt hv B m hmA hmK hkB
  refine ⟨hpF, hpG, fun u hu hne => ?_⟩
  rcases Nat.lt_trichotomy u.val m.val with hum | heq | hmu
  · rcases hLt u hu hum with ⟨hFind, hbuF, huAF, _⟩ | ⟨_, huA, huMiss, huAg, huG⟩
    · have hkLo : ∀ w : Fin n, lo₀ ≤ w.val → cfg.kNext w = f09NextOne n B w := fun w hw => by
        rcases Nat.lt_trichotomy w.val m.val with hwm | heq | hmw
        · rcases hLt w hw hwm with ⟨_, _, _, h⟩ | ⟨hbT, _⟩; exact h
          rw [(findBitFromAux_some n B (n - lo₀) lo₀ m hFind).2.2 w.val hw hwm] at hbT; cases hbT
        · rw [Fin.ext heq]; exact hmK
        · by_cases hbw : f09Bit B w.val = true; exact hkB w hmw hbw
          exact (hInGt w hmw (Bool.eq_false_iff.mpr hbw)).2.1
      refine ⟨(f09_inactive_lt_start_fg hv B lo₀ hkLo (.f m)
          (fun r hr => by rw [f09_f_upperBand_spec hv m hmA r hr, hFind]) u hu hbuF huAF).1, fun hmG =>
        (f09_inactive_lt_start_fg hv B lo₀ hkLo (.g m) (fun r hr => by
          rw [(f09_upperBand_spec hv).2.2.2.2.1 m r hmA hr, f09_bool_ite_true hmG, hFind]) u hu hbuF huAF).2⟩
    · have hS := hSkip u hum huA huMiss huAg; exact ⟨hS.1, fun hmG => hS.2 hmG (huG hmG)⟩
  · exact False.elim (hne (Fin.ext heq))
  · by_cases hb : f09Bit B u.val = true
    · obtain ⟨huA, huG⟩ := hActGt u hmu hb; have hH := hHi u hmu hb huA (hkB u hmu hb)
      exact ⟨hH.1, fun hmG => hH.2 hmG huG⟩
    · have hbuF := Bool.eq_false_iff.mpr hb; obtain ⟨huAF, huK, huGF⟩ := hInGt u hmu hbuF
      have hI := f09_upperBest_inactive_gt hv B m hmA hmK hkB u hmu hbuF huAF huK
      exact ⟨hI.1, fun hmG => hI.2 hmG huGF⟩


end PNP.Friedmann09StrategyIterCounterLBCore
