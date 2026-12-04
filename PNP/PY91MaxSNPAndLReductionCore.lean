/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# `MAX SNP₀`, `L`-Reductions, and Combinatorial Optimization Core (Papadimitriou–Yannakakis 1991)

This module formalizes the foundational optimization, approximation, reducibility, and descriptive
logic framework of Christos H. Papadimitriou and Mihalis Yannakakis (*"Optimization, approximation,
and complexity classes"*, *J. Comput. Syst. Sci.* 43(3):425–440, 1991,
`doi:10.1016/0022-0000(91)90023-x`; preliminary version in *20th ACM STOC*, pp. 229–234, 1988,
`doi:10.1145/62212.62233`):

1. **Cobham-Style Polynomial-Time Computation (`Val`, `PolyProg`, `ValCodec`, `PolyTime`):**
   - Defines structured data values `Val` (`bool`, `nat`, `pair`, `list`) with binary integer sizing
     `Val.size` (`≥ 1`), and an inductive bounded-recursion polynomial-time program AST `PolyProg`
     whose every program unconditionally satisfies polynomial output-size and step-count bounds
     (`polyProg_poly_time`).
   - Provides composable `ValCodec` encodings and closure theorems (`polyTime_id`, `polyTime_comp`,
     `polyTime_pair`, `polyTime_ite`, `polyTime_listMap`, `polyTime_listFilter`,
     `polyTime_listFlatMap`, `polyTime_listFold`, `polyTime_rangeBounded`) so polynomial-time
     algorithms and reductions are genuinely constructive and immune to noncomputable choice.

2. **Combinatorial Maximization Problems, `APX`, `PTAS`, & `L`-Reductions:**
   - Defines `MaxOptProblem`, computable exact optimum `OPT`, constant-factor approximation
     `ConstApprox` / `InAPX`, and polynomial-time approximation scheme `HasPTAS`.
   - Defines `LReduction A B α β` (`OPT_B(f x) ≤ α · OPT_A(x)` and
     `OPT_A(x) - val_A(x, g x y) ≤ β · (OPT_B(f x) - val_B(f x, y))`) and `APReduction`.
   - Proves `lReduction_refl`, `lReduction_trans` (`(α₁ * α₂, β₁ * β₂)`),
     `lReduction_preserves_const_approx` (under the sharp threshold `α * β * (1 - c) < 1`),
     `lReduction_preserves_ptas` (`ε ↦ ε / (α * β)`), and an explicit sharpness counterexample
     (`lReduction_const_approx_gap_sharpness`) when `α * β * (1 - c) ≥ 1`.

3. **Descriptive Complexity of `MAX SNP₀` & `MAX SNP` Closure:**
   - Defines finite relational signatures `MaxSNPSig`, relational structures `RelStruct`,
     quantifier-free first-order formulas `QFForm`, and existential second-order maximization
     `maxSNP0Problem sig φ` (`max_S |{x̄ : φ(x̄, G, S)}|`).
   - Defines `InMaxSNP` as the `≤_L`-downward closure of `MAX SNP₀`.

4. **Canonical Optimization Problems & Explicit `MAX SNP₀` Encodings:**
   - Defines combinatorial maximization problems `max3SAT`, `maxE3SAT`, `max3SATB`, `max2SAT`,
     `maxNAE3SAT`, `maxCut`, `maxCutMulti`, and `maxISB`, together with explicit `MAX SNP₀`
     encodings (`max3satMaxSNP0`, `max2satMaxSNP0`, `maxNAE3satMaxSNP0`, `maxCutMaxSNP0`,
     `maxISBMaxSNP0`) and exact `(1, 1)` `L`-reduction witnesses proving all five belong to
     `InMaxSNP`.
-/

set_option autoImplicit false

namespace PNP.PY91

/-! ## Section 1: Structured Values and Cobham-Style Polynomial-Time Programs -/

/-- Structured data values manipulated by polynomial-time algorithms and reductions. -/
inductive Val : Type where
  | bool (b : Bool) : Val
  | nat (n : Nat) : Val
  | pair (a b : Val) : Val
  | list (xs : List Val) : Val
  deriving Inhabited

mutual
/-- Structural Boolean equality on `Val`. -/
def Val.beq : Val → Val → Bool
  | .bool a, .bool b => a == b
  | .nat a, .nat b => a == b
  | .pair a₁ b₁, .pair a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .list xs, .list ys => Val.listBeq xs ys
  | _, _ => false

/-- Structural Boolean equality on `List Val`. -/
def Val.listBeq : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && Val.listBeq xs ys
  | _, _ => false
end

mutual
private theorem val_beq_iff : ∀ a b : Val, a.beq b = true ↔ a = b
  | .bool a, .bool b => by simp [Val.beq]
  | .nat a, .nat b => by simp [Val.beq]
  | .pair a₁ b₁, .pair a₂ b₂ => by
      simp only [Val.beq, Bool.and_eq_true, val_beq_iff a₁ a₂, val_beq_iff b₁ b₂]
      exact ⟨fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  | .list xs, .list ys => by
      simp only [Val.beq, val_listBeq_iff xs ys]
      exact ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
  | .bool _, .nat _ | .bool _, .pair _ _ | .bool _, .list _
  | .nat _, .bool _ | .nat _, .pair _ _ | .nat _, .list _
  | .pair _ _, .bool _ | .pair _ _, .nat _ | .pair _ _, .list _
  | .list _, .bool _ | .list _, .nat _ | .list _, .pair _ _ => by simp [Val.beq]

private theorem val_listBeq_iff : ∀ xs ys : List Val, Val.listBeq xs ys = true ↔ xs = ys
  | [], [] => by simp [Val.listBeq]
  | x :: xs, y :: ys => by
      simp only [Val.listBeq, Bool.and_eq_true, val_beq_iff x y, val_listBeq_iff xs ys]
      exact ⟨fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  | [], _ :: _ | _ :: _, [] => by simp [Val.listBeq]
end

/-- Decidable equality on `Val`. -/
instance instDecidableEqVal : DecidableEq Val := fun a b =>
  if h : a.beq b = true then isTrue ((val_beq_iff a b).mp h)
  else isFalse fun heq => h ((val_beq_iff a b).mpr heq)

mutual
/-- Bit-length-respecting size of a `Val`, using `Nat.log2 n + 1` for binary integers and `1`
for Booleans and list/pair constructors. -/
def Val.size : Val → Nat
  | .bool _ => 1
  | .nat n => Nat.log2 n + 1
  | .pair a b => a.size + b.size + 1
  | .list xs => 1 + Val.listSize xs

/-- Total size of all elements in a `List Val`. -/
def Val.listSize : List Val → Nat
  | [] => 0
  | x :: xs => x.size + Val.listSize xs
end

/-- Every `Val` has positive size `≥ 1`. -/
theorem Val.size_pos (v : Val) : 1 ≤ v.size := by
  cases v <;> simp [Val.size]

/-- `Val.listSize` distributes over list append. -/
theorem Val.listSize_append (xs ys : List Val) :
    Val.listSize (xs ++ ys) = Val.listSize xs + Val.listSize ys := by
  induction xs with
  | nil => simp [Val.listSize]
  | cons x xs ih => simp [Val.listSize, ih, Nat.add_assoc]

/-- The total element size of a list is at least its length. -/
theorem Val.listSize_ge_length (xs : List Val) : xs.length ≤ Val.listSize xs := by
  induction xs with
  | nil => simp [Val.listSize]
  | cons x xs ih =>
      have hx := x.size_pos
      simp only [List.length_cons, Val.listSize]
      omega

/-- Every member of a list has size at most `Val.listSize xs`. -/
theorem Val.mem_size_le_listSize {x : Val} {xs : List Val} (hx : x ∈ xs) :
    x.size ≤ Val.listSize xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp [Val.listSize]
      · have := ih hmem
        simp [Val.listSize]
        omega

/-- Replacing one element in a list increases `Val.listSize` by at most the new element's size. -/
theorem Val.listSize_set_le (xs : List Val) (i : Nat) (w : Val) :
    Val.listSize (xs.set i w) ≤ Val.listSize xs + w.size := by
  induction xs generalizing i with
  | nil => simp [Val.listSize]
  | cons x xs ih =>
      cases i with
      | zero =>
          simp [List.set, Val.listSize]
          omega
      | succ i =>
          have := ih i
          simp only [List.set, Val.listSize]
          omega

/-- Uniform elementwise size bound on `xs.map f` yields `xs.length * M` bound on `listSize`. -/
theorem Val.listSize_map_le {α : Type} (xs : List α) (f : α → Val) (M : Nat)
    (hf : ∀ x ∈ xs, (f x).size ≤ M) :
    Val.listSize (xs.map f) ≤ xs.length * M := by
  induction xs with
  | nil => simp [Val.listSize]
  | cons x xs ih =>
      have h1 := hf x List.mem_cons_self
      have h2 := ih fun y hy => hf y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, Val.listSize, List.length_cons, Nat.succ_mul]
      omega

/-- Extract a Boolean from a `Val` (`false` on non-Booleans). -/
def Val.toBool : Val → Bool
  | .bool b => b
  | _ => false

/-- Extract a natural number from a `Val` (`0` on non-naturals). -/
def Val.toNat : Val → Nat
  | .nat n => n
  | _ => 0

/-- Extract the first projection of a `Val.pair` (`.bool false` otherwise). -/
def Val.fst : Val → Val
  | .pair a _ => a
  | _ => .bool false

/-- Extract the second projection of a `Val.pair` (`.bool false` otherwise). -/
def Val.snd : Val → Val
  | .pair _ b => b
  | _ => .bool false

/-- Extract the underlying list of a `Val.list` (`[]` otherwise). -/
def Val.toList : Val → List Val
  | .list xs => xs
  | _ => []

/-- Clamp a `Val` to `.bool false` if its size exceeds `cap`. -/
def Val.clamp (cap : Nat) (v : Val) : Val :=
  if v.size ≤ cap then v else .bool false

/-- Clamped values always have size at most `max 1 cap`. -/
theorem Val.clamp_size_le (cap : Nat) (v : Val) : (Val.clamp cap v).size ≤ max 1 cap := by
  dsimp only [Val.clamp]
  split_ifs with h
  · exact le_trans h (le_max_right 1 cap)
  · simp [Val.size]

/-- Cobham-style polynomial-time program AST over `Val` with polynomially capped list folds and
bounded range generation. -/
inductive PolyProg : Type where
  | id : PolyProg
  | const (c : Val) : PolyProg
  | comp (f g : PolyProg) : PolyProg
  | pair (f g : PolyProg) : PolyProg
  | fst : PolyProg
  | snd : PolyProg
  | ite (c t f : PolyProg) : PolyProg
  | eqVal : PolyProg
  | natAdd : PolyProg
  | natSub : PolyProg
  | natMul : PolyProg
  | natDiv : PolyProg
  | natMod : PolyProg
  | natLe : PolyProg
  | natLt : PolyProg
  | listNil : PolyProg
  | listCons : PolyProg
  | listHead : PolyProg
  | listTail : PolyProg
  | listNull : PolyProg
  | listLen : PolyProg
  | listAppend : PolyProg
  | listGet : PolyProg
  | listSet : PolyProg
  | rangeBounded (capC capD : Nat) : PolyProg
  | listMap (f : PolyProg) : PolyProg
  | listFilter (p : PolyProg) : PolyProg
  | listFold (step init : PolyProg) (capC capD : Nat) : PolyProg

/-- Deterministic denotational semantics of `PolyProg` on `Val`. -/
def PolyProg.eval : PolyProg → Val → Val
  | .id, v => v
  | .const c, _ => c
  | .comp f g, v => f.eval (g.eval v)
  | .pair f g, v => .pair (f.eval v) (g.eval v)
  | .fst, v => v.fst
  | .snd, v => v.snd
  | .ite c t f, v => if (c.eval v).toBool then t.eval v else f.eval v
  | .eqVal, v => match v with | .pair a b => .bool (decide (a = b)) | _ => .bool false
  | .natAdd, v => match v with | .pair (.nat a) (.nat b) => .nat (a + b) | _ => .nat 0
  | .natSub, v => match v with | .pair (.nat a) (.nat b) => .nat (a - b) | _ => .nat 0
  | .natMul, v => match v with | .pair (.nat a) (.nat b) => .nat (a * b) | _ => .nat 0
  | .natDiv, v => match v with | .pair (.nat a) (.nat b) => .nat (a / b) | _ => .nat 0
  | .natMod, v => match v with | .pair (.nat a) (.nat b) => .nat (a % b) | _ => .nat 0
  | .natLe, v => match v with | .pair (.nat a) (.nat b) => .bool (decide (a ≤ b)) | _ => .bool false
  | .natLt, v => match v with | .pair (.nat a) (.nat b) => .bool (decide (a < b)) | _ => .bool false
  | .listNil, _ => .list []
  | .listCons, v => match v with | .pair x (.list xs) => .list (x :: xs) | _ => .list []
  | .listHead, v => match v with | .list (x :: _) => x | _ => .bool false
  | .listTail, v => match v with | .list (_ :: xs) => .list xs | _ => .list []
  | .listNull, v => match v with | .list xs => .bool xs.isEmpty | _ => .bool false
  | .listLen, v => match v with | .list xs => .nat xs.length | _ => .nat 0
  | .listAppend, v => match v with | .pair (.list xs) (.list ys) => .list (xs ++ ys) | _ => .list []
  | .listGet, v => match v with | .pair (.list xs) (.nat i) => xs.getD i (.bool false) | _ => .bool false
  | .listSet, v => match v with | .pair (.list xs) (.pair (.nat i) w) => .list (xs.set i w) | _ => .list []
  | .rangeBounded capC capD, v => match v with
      | .pair env (.nat n) => .list ((List.range (min n (capC * (env.size + 1) ^ capD))).map Val.nat)
      | _ => .list []
  | .listMap f, v => match v with
      | .pair env (.list xs) => .list (xs.map fun x => f.eval (.pair env x))
      | _ => .list []
  | .listFilter p, v => match v with
      | .pair env (.list xs) => .list (xs.filter fun x => (p.eval (.pair env x)).toBool)
      | _ => .list []
  | .listFold step init capC capD, v => match v with
      | .pair env (.list xs) =>
          let cap := capC * (v.size + 1) ^ capD
          xs.foldl (fun acc x => Val.clamp cap (step.eval (.pair env (.pair acc x))))
            (Val.clamp cap (init.eval env))
      | _ => .bool false

mutual
/-- Step-counter helper for bounded `listFold` executions. -/
def PolyProg.foldSteps (step : PolyProg) (cap : Nat) (env : Val) : Val → List Val → Nat
  | _, [] => 1
  | acc, x :: rest =>
      step.steps (.pair env (.pair acc x)) + 1 +
        PolyProg.foldSteps step cap env (Val.clamp cap (step.eval (.pair env (.pair acc x)))) rest

/-- Explicit step-cost counter for `PolyProg` executions. -/
def PolyProg.steps : PolyProg → Val → Nat
  | .id, _ | .const _, _ | .fst, _ | .snd, _ | .listNil, _ | .listCons, _
  | .listHead, _ | .listTail, _ | .listNull, _ | .listLen, _ => 1
  | .comp f g, v => g.steps v + f.steps (g.eval v) + 1
  | .pair f g, v => f.steps v + g.steps v + 1
  | .ite c t f, v => c.steps v + (if (c.eval v).toBool then t.steps v else f.steps v) + 1
  | .eqVal, v | .natAdd, v | .natSub, v | .natLe, v | .natLt, v
  | .listAppend, v | .listGet, v | .listSet, v => v.size + 1
  | .natMul, v | .natDiv, v | .natMod, v => (v.size + 1) ^ 2
  | .rangeBounded capC capD, v => match v with
      | .pair env (.nat n) => min n (capC * (env.size + 1) ^ capD) + 1
      | _ => 1
  | .listMap f, v => match v with
      | .pair env (.list xs) => 1 + (xs.map fun x => f.steps (.pair env x) + 1).sum | _ => 1
  | .listFilter p, v => match v with
      | .pair env (.list xs) => 1 + (xs.map fun x => p.steps (.pair env x) + 1).sum | _ => 1
  | .listFold step init capC capD, v => match v with
      | .pair env (.list xs) =>
          let cap := capC * (v.size + 1) ^ capD
          init.steps env + PolyProg.foldSteps step cap env (Val.clamp cap (init.eval env)) xs
      | _ => 1
end

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

private theorem nat_log2_add_le (a b : Nat) :
    Nat.log2 (a + b) ≤ max (Nat.log2 a) (Nat.log2 b) + 1 := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · simp [hab]
  · refine Nat.le_of_lt_succ ?_
    refine (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.ne_of_gt hab)).mpr ?_
    have ha : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide) a
    have hb : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
    set m := max (Nat.log 2 a) (Nat.log 2 b)
    have ha' : 2 ^ (Nat.log 2 a + 1) ≤ 2 ^ (m + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_left _ _))
    have hb' : 2 ^ (Nat.log 2 b + 1) ≤ 2 ^ (m + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_right _ _))
    calc a + b < 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
      _ = 2 ^ (m + 1) * 2 := by omega
      _ = 2 ^ (m + 2) := (Nat.pow_succ 2 (m + 1)).symm

private theorem nat_log2_mul_le (a b : Nat) :
    Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      refine Nat.le_of_lt_succ ?_
      refine (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.ne_of_gt (Nat.mul_pos ha hb))).mpr ?_
      have ha' : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide) a
      have hb' : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
      calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul_of_lt_of_lt ha' hb'
        _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
            rw [← Nat.pow_add]; congr 1; omega

private theorem poly_mono {C d : Nat} {x y : Nat} (hx : x ≤ y) :
    C * (x + 1) ^ d ≤ C * (y + 1) ^ d :=
  Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ hx) d)

private theorem poly_combine_sum {C₁ d₁ C₂ d₂ n : Nat} (hn : 1 ≤ n) :
    C₁ * n ^ d₁ + C₂ * n ^ d₂ ≤ (C₁ + C₂) * n ^ (max d₁ d₂) := by
  have h1 : n ^ d₁ ≤ n ^ (max d₁ d₂) := Nat.pow_le_pow_right hn (le_max_left _ _)
  have h2 : n ^ d₂ ≤ n ^ (max d₁ d₂) := Nat.pow_le_pow_right hn (le_max_right _ _)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left C₁ h1) (Nat.mul_le_mul_left C₂ h2)

private theorem list_sum_map_le {α : Type} (xs : List α) (f : α → Nat) (M : Nat)
    (hf : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have h1 := hf x List.mem_cons_self
      have h2 := ih fun y hy => hf y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

private theorem val_listGet_size_le (xs : List Val) (i : Nat) :
    (xs.getD i (.bool false)).size ≤ Val.listSize xs + 1 := by
  induction xs generalizing i with
  | nil => simp [List.getD, Val.size]
  | cons x xs ih =>
      cases i with
      | zero => simp [List.getD, Val.listSize]; omega
      | succ i =>
          have := ih i
          simp only [List.getD_cons_succ, Val.listSize]
          omega

private theorem poly_nat_shr_bound (op : Nat → Nat → Nat) (hop : ∀ m n, op m n ≤ m) (v : Val) :
    (match v with
     | .pair (.nat a) (.nat b) => Val.nat (op a b)
     | _ => .nat 0).size ≤ 1 * (v.size + 1) ^ 2 := by
  have h1 : 1 ≤ (v.size + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  cases v with
  | pair a b =>
      cases a with
      | nat m =>
          cases b with
          | nat n =>
              have hm := nat_log2_mono (hop m n)
              simp only [Val.size, Nat.one_mul]
              have := Nat.zero_le (Nat.log2 m); have := Nat.zero_le (Nat.log2 n)
              nlinarith
          | _ => simp only [Val.size, Nat.log2_zero, Nat.zero_add, Nat.one_mul]; exact h1
      | _ => simp only [Val.size, Nat.log2_zero, Nat.zero_add, Nat.one_mul]; exact h1
  | _ => simp only [Val.size, Nat.log2_zero, Nat.zero_add, Nat.one_mul]; exact h1

private theorem poly_triv_pair {C d : Nat} (hC : 1 ≤ C) (x : Nat) :
    1 ≤ C * (x + 1) ^ d ∧ 1 ≤ C * (x + 1) ^ d :=
  ⟨Nat.mul_pos hC (Nat.pow_pos (Nat.succ_pos x)),
   Nat.mul_pos hC (Nat.pow_pos (Nat.succ_pos x))⟩

/-- **Unconditional Polynomial-Time Soundness of `PolyProg` (`polyProg_poly_time`):**
every program `p : PolyProg` runs in `O(|v|^d)` steps and produces an output of size `O(|v|^d)`. -/
theorem polyProg_poly_time (p : PolyProg) :
    ∃ C d : Nat, 1 ≤ C ∧ ∀ v : Val,
      (p.eval v).size ≤ C * (v.size + 1) ^ d ∧ p.steps v ≤ C * (v.size + 1) ^ d := by
  induction p with
  | id => exact ⟨1, 1, le_rfl, fun v => by simp [PolyProg.eval, PolyProg.steps]⟩
  | const c =>
      exact ⟨max c.size 1, 0, le_max_right _ _, fun _ => by
        simp [PolyProg.eval, PolyProg.steps]⟩
  | comp f g ihf ihg =>
      rcases ihf with ⟨Cf, df, _, hf⟩; rcases ihg with ⟨Cg, dg, _, hg⟩
      let C := Cf * (Cg + 1) ^ df + Cg + 1; let d := max dg (df * dg)
      refine ⟨C, d, by omega, fun v => ?_⟩
      have hgv := hg v; have hfv := hf (g.eval v)
      have hpowd : 1 ≤ (v.size + 1) ^ d := Nat.one_le_pow _ _ (by omega)
      have h1 : (g.eval v).size + 1 ≤ (Cg + 1) * (v.size + 1) ^ dg := by
        have hpow : 1 ≤ (v.size + 1) ^ dg := Nat.one_le_pow _ _ (by omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : Cf * ((g.eval v).size + 1) ^ df ≤ Cf * (Cg + 1) ^ df * (v.size + 1) ^ d := by
        have hp : ((g.eval v).size + 1) ^ df ≤ (Cg + 1) ^ df * (v.size + 1) ^ (df * dg) := by
          calc ((g.eval v).size + 1) ^ df ≤ ((Cg + 1) * (v.size + 1) ^ dg) ^ df := Nat.pow_le_pow_left h1 df
            _ = (Cg + 1) ^ df * (v.size + 1) ^ (dg * df) := by rw [Nat.mul_pow, ← Nat.pow_mul]
            _ = _ := by rw [Nat.mul_comm dg df]
        calc Cf * ((g.eval v).size + 1) ^ df
            ≤ (Cf * (Cg + 1) ^ df) * (v.size + 1) ^ (df * dg) := by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cf hp
          _ ≤ (Cf * (Cg + 1) ^ df) * (v.size + 1) ^ d :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      have h3 : Cf * (Cg + 1) ^ df * (v.size + 1) ^ d ≤ C * (v.size + 1) ^ d :=
        Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
      have h5 : Cg * (v.size + 1) ^ dg ≤ Cg * (v.size + 1) ^ d :=
        Nat.mul_le_mul_left Cg (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      refine ⟨le_trans hfv.1 (le_trans h2 h3), ?_⟩
      simp only [PolyProg.steps]
      have ha : g.steps v + f.steps (g.eval v) + 1 ≤ (Cg + Cf * (Cg + 1) ^ df + 1) * (v.size + 1) ^ d := by
        have hfb := le_trans hfv.2 h2; nlinarith
      exact ha.trans_eq (by dsimp only [C]; ring)
  | pair f g ihf ihg =>
      rcases ihf with ⟨Cf, df, _, hf⟩; rcases ihg with ⟨Cg, dg, _, hg⟩
      refine ⟨Cf + Cg + 1, max df dg, by omega, fun v => ?_⟩
      have h1 := hf v; have h2 := hg v; have hn : 1 ≤ v.size + 1 := by omega
      have hpow : 1 ≤ (v.size + 1) ^ max df dg := Nat.one_le_pow _ _ hn
      have hc := poly_combine_sum (C₁ := Cf) (d₁ := df) (C₂ := Cg) (d₂ := dg) hn
      have hc' : (Cf + Cg) * (v.size + 1) ^ max df dg + 1 ≤ (Cf + Cg + 1) * (v.size + 1) ^ max df dg := by nlinarith
      exact ⟨by simpa [PolyProg.eval, Val.size] using le_trans (by omega) (le_trans (Nat.add_le_add_right hc 1) hc'),
             by simpa [PolyProg.steps] using le_trans (by omega) (le_trans (Nat.add_le_add_right hc 1) hc')⟩
  | fst =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩
      (cases v <;> simp [PolyProg.eval, PolyProg.steps, Val.fst, Val.size]); omega
  | snd =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩
      (cases v <;> simp [PolyProg.eval, PolyProg.steps, Val.snd, Val.size]); omega
  | ite c t f ihc iht ihf =>
      rcases ihc with ⟨Cc, dc, _, hc⟩; rcases iht with ⟨Ct, dt, _, ht⟩; rcases ihf with ⟨Cf, df, _, hf⟩
      let C := Cc + Ct + Cf + 1; let d := max dc (max dt df)
      refine ⟨C, d, by omega, fun v => ?_⟩
      have hcv := hc v; have htv := ht v; have hfv := hf v; have hn : 1 ≤ v.size + 1 := by omega
      have hpow : 1 ≤ (v.size + 1) ^ d := Nat.one_le_pow _ _ hn
      have hc' : c.steps v ≤ Cc * (v.size + 1) ^ d :=
        le_trans hcv.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have ht' : Ct * (v.size + 1) ^ dt ≤ Ct * (v.size + 1) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_right _ _)))
      have hf' : Cf * (v.size + 1) ^ df ≤ Cf * (v.size + 1) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_right _ _) (le_max_right _ _)))
      constructor
      · dsimp only [PolyProg.eval]; split_ifs
        · exact le_trans (le_trans htv.1 ht') (Nat.mul_le_mul_right _ (by dsimp only [C]; omega))
        · exact le_trans (le_trans hfv.1 hf') (Nat.mul_le_mul_right _ (by dsimp only [C]; omega))
      · simp only [PolyProg.steps]; split_ifs <;> · dsimp only [C]; nlinarith
  | eqVal => refine ⟨1, 1, le_rfl, fun v => by cases v <;> simp [PolyProg.eval, PolyProg.steps, Val.size]⟩
  | natAdd =>
      refine ⟨2, 1, by decide, fun v => ?_⟩
      cases v with
      | pair a b =>
          cases a with
          | nat m =>
              cases b with
              | nat n => have := nat_log2_add_le m n; simp [PolyProg.eval, PolyProg.steps, Val.size]; omega
              | _ => simp [PolyProg.eval, PolyProg.steps, Val.size]; omega
          | _ => simp [PolyProg.eval, PolyProg.steps, Val.size]; omega
      | _ => simp [PolyProg.eval, PolyProg.steps, Val.size]; try omega
  | natSub =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩
      cases v with
      | pair a b =>
          cases a with
          | nat m =>
              cases b with
              | nat n => have := nat_log2_mono (Nat.sub_le m n); simp [PolyProg.eval, PolyProg.steps, Val.size]; omega
              | _ => simp [PolyProg.eval, PolyProg.steps, Val.size]
          | _ => simp [PolyProg.eval, PolyProg.steps, Val.size]
      | _ => simp [PolyProg.eval, PolyProg.steps, Val.size]
  | natMul =>
      refine ⟨1, 2, le_rfl, fun v => ?_⟩
      have h1 : 1 ≤ (v.size + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      cases v with
      | pair a b =>
          cases a with
          | nat m =>
              cases b with
              | nat n =>
                  have := nat_log2_mul_le m n
                  simp only [PolyProg.eval, PolyProg.steps, Val.size, Nat.one_mul]
                  have hm1 : 1 ≤ Nat.log2 m + 1 := by omega
                  have hn1 : 1 ≤ Nat.log2 n + 1 := by omega
                  exact ⟨by nlinarith, le_rfl⟩
              | _ => simp only [PolyProg.eval, PolyProg.steps, Val.size, Nat.one_mul]; exact ⟨h1, le_rfl⟩
          | _ => simp only [PolyProg.eval, PolyProg.steps, Val.size, Nat.one_mul]; exact ⟨h1, le_rfl⟩
      | _ => simp only [PolyProg.eval, PolyProg.steps, Val.size, Nat.one_mul]; exact ⟨h1, le_rfl⟩
  | natDiv => exact ⟨1, 2, le_rfl, fun v => ⟨poly_nat_shr_bound (· / ·) Nat.div_le_self v, by simp [PolyProg.steps]⟩⟩
  | natMod => exact ⟨1, 2, le_rfl, fun v => ⟨poly_nat_shr_bound (· % ·) Nat.mod_le v, by simp [PolyProg.steps]⟩⟩
  | natLe =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩
      cases v with
      | pair a b => cases a <;> cases b <;> simp [PolyProg.eval, PolyProg.steps, Val.size]
      | _ => simp [PolyProg.eval, PolyProg.steps, Val.size]
  | natLt =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩
      cases v with
      | pair a b => cases a <;> cases b <;> simp [PolyProg.eval, PolyProg.steps, Val.size]
      | _ => simp [PolyProg.eval, PolyProg.steps, Val.size]
  | listNil => exact ⟨1, 0, le_rfl, fun _ => by simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]⟩
  | listCons =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩; have hv := Val.size_pos v
      cases v with
      | pair x y =>
          have hx := Val.size_pos x; have hy := Val.size_pos y
          (cases y <;> simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]); omega
      | _ => simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]
  | listHead =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩; have hv := Val.size_pos v
      cases v with
      | list xs =>
          cases xs with
          | nil => simp [PolyProg.eval, PolyProg.steps, Val.size]
          | cons _ _ => simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]; omega
      | _ => simp [PolyProg.eval, PolyProg.steps, Val.size]
  | listTail =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩; have hv := Val.size_pos v
      cases v with
      | list xs =>
          cases xs with
          | nil => simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]
          | cons _ _ => simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]; omega
      | _ => simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]
  | listNull => exact ⟨1, 1, le_rfl, fun v => by cases v <;> simp [PolyProg.eval, PolyProg.steps, Val.size]⟩
  | listLen =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩
      cases v with
      | list xs =>
          have hl := Val.listSize_ge_length xs
          have hlog : Nat.log2 xs.length ≤ xs.length := by
            rw [Nat.log2_eq_log_two]; rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
            · simp [h0]
            · exact (Nat.log_lt_self 2 (Nat.ne_of_gt hpos)).le
          simp only [PolyProg.eval, PolyProg.steps, Val.size, Nat.one_mul, Nat.pow_one]; omega
      | _ => simp [PolyProg.eval, PolyProg.steps, Val.size]
  | listAppend =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩; have hv := Val.size_pos v
      cases v with
      | pair a b =>
          have ha := Val.size_pos a; have hb := Val.size_pos b
          (cases a <;> cases b <;>
            simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize, Val.listSize_append]); omega
      | _ => simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]
  | listGet =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩; have hv := Val.size_pos v
      cases v with
      | pair a b =>
          have ha := Val.size_pos a; have hb := Val.size_pos b
          rcases a with _ | _ | _ | xs <;> rcases b with _ | i | _ | _ <;>
            try (simp [PolyProg.eval, PolyProg.steps, Val.size]; done)
          have := val_listGet_size_le xs i
          simp only [PolyProg.eval, PolyProg.steps, Val.size, Nat.one_mul, Nat.pow_one]; omega
      | _ => simp [PolyProg.eval, PolyProg.steps, Val.size]
  | listSet =>
      refine ⟨1, 1, le_rfl, fun v => ?_⟩
      cases v with
      | pair a bc =>
          rcases a with _ | _ | _ | xs <;> rcases bc with _ | _ | ⟨b, c⟩ | _ <;>
            try (simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]; done)
          rcases b with _ | i | _ | _ <;> try (simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]; done)
          have hset := Val.listSize_set_le xs i c
          simp only [PolyProg.eval, PolyProg.steps, Val.size, Nat.one_mul, Nat.pow_one]; omega
      | _ => simp [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]
  | rangeBounded capC capD =>
      refine ⟨(capC + 1) * (capC + 1) + 1, 2 * capD + 1, by omega, fun v => ?_⟩
      cases v with
      | pair env y =>
          cases y with
          | nat n =>
              simp only [PolyProg.eval, PolyProg.steps]
              set cap := capC * (env.size + 1) ^ capD; set m := min n cap
              set N := (Val.pair env (.nat n)).size + 1; have hN : 1 ≤ N := by omega
              have hm : m ≤ cap := min_le_right n cap
              have henv : env.size + 1 ≤ N := by simp [N, Val.size]; omega
              have hcap : cap ≤ capC * N ^ capD := Nat.mul_le_mul_left capC (Nat.pow_le_pow_left henv capD)
              have hmap : Val.listSize ((List.range m).map Val.nat) ≤ m * (cap + 1) := by
                have hle := Val.listSize_map_le (List.range m) Val.nat (cap + 1) fun k hk => by
                  have hkm := List.mem_range.mp hk
                  have hlog : Nat.log2 k ≤ k := by
                    rw [Nat.log2_eq_log_two]; rcases Nat.eq_zero_or_pos k with rfl | hk0
                    · simp
                    · exact (Nat.log_lt_self 2 (Nat.ne_of_gt hk0)).le
                  simp only [Val.size]; omega
                rwa [List.length_range] at hle
              have hcap1 : cap + 1 ≤ (capC + 1) * N ^ capD := by
                have := Nat.one_le_pow capD N hN; rw [Nat.add_mul, Nat.one_mul]; omega
              have hprod : m * (cap + 1) ≤ capC * (capC + 1) * N ^ (2 * capD) := by
                calc m * (cap + 1) ≤ cap * (cap + 1) := Nat.mul_le_mul_right _ hm
                  _ ≤ (capC * N ^ capD) * ((capC + 1) * N ^ capD) := Nat.mul_le_mul hcap hcap1
                  _ = capC * (capC + 1) * (N ^ capD * N ^ capD) := by ring
                  _ = capC * (capC + 1) * N ^ (2 * capD) := by rw [← Nat.pow_add, Nat.two_mul]
              have hpow2 := Nat.pow_le_pow_right hN (show 2 * capD ≤ 2 * capD + 1 by omega)
              have hpow3 := Nat.pow_le_pow_right hN (show capD ≤ 2 * capD + 1 by omega)
              have hpow4 : 1 ≤ N ^ (2 * capD + 1) := Nat.one_le_pow _ _ hN
              have hmul_le : capC * (capC + 1) * N ^ (2 * capD) ≤ (capC + 1) * (capC + 1) * N ^ (2 * capD + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ capC)) hpow2
              exact ⟨by simp only [Val.size]; nlinarith, by nlinarith⟩
          | _ => simp only [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]; exact poly_triv_pair (by omega) _
      | _ => simp only [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]; exact poly_triv_pair (by omega) _
  | listMap f ihf =>
      rcases ihf with ⟨Cf, df, hCf, hf⟩; refine ⟨Cf + 2, df + 1, by omega, fun v => ?_⟩
      cases v with
      | pair env y =>
          cases y with
          | list xs =>
              set N := (Val.pair env (.list xs)).size + 1; have hN : 1 ≤ N := by omega
              simp only [PolyProg.eval, PolyProg.steps]
              have hvs : ∀ x ∈ xs, (Val.pair env x).size ≤ (Val.pair env (.list xs)).size := fun x hx => by
                have := Val.mem_size_le_listSize hx; simp [Val.size]; omega
              have hmap_sz := Val.listSize_map_le xs (fun x => f.eval (.pair env x)) (Cf * N ^ df)
                fun x hx => le_trans (hf (.pair env x)).1 (poly_mono (hvs x hx))
              have hmap_st := list_sum_map_le xs (fun x => f.steps (.pair env x) + 1) (Cf * N ^ df + 1)
                fun x hx => Nat.succ_le_succ (le_trans (hf (.pair env x)).2 (poly_mono (hvs x hx)))
              have hxs_N : xs.length ≤ N := by have := Val.listSize_ge_length xs; simp [N, Val.size]; omega
              have hp1 : N ≤ N ^ (df + 1) := Nat.le_self_pow (by omega) N
              have hp0 : 1 ≤ N ^ (df + 1) := Nat.one_le_pow _ _ hN
              have hsz1 : Val.listSize (xs.map fun x => f.eval (.pair env x)) ≤ Cf * N ^ (df + 1) := by
                have hmul := Nat.mul_le_mul_right (Cf * N ^ df) hxs_N; rw [Nat.pow_succ]; nlinarith
              have hst1 : (xs.map fun x => f.steps (.pair env x) + 1).sum ≤ Cf * N ^ (df + 1) + N := by
                have hmul := Nat.mul_le_mul_right (Cf * N ^ df + 1) hxs_N; rw [Nat.pow_succ]; nlinarith
              change 1 + Val.listSize (xs.map fun x => f.eval (.pair env x)) ≤ (Cf + 2) * N ^ (df + 1) ∧
                1 + (xs.map fun x => f.steps (.pair env x) + 1).sum ≤ (Cf + 2) * N ^ (df + 1)
              exact ⟨by nlinarith, by nlinarith⟩
          | _ => simp only [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]; exact poly_triv_pair (by omega) _
      | _ => simp only [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]; exact poly_triv_pair (by omega) _
  | listFilter p ihp =>
      rcases ihp with ⟨Cp, dp, hCp, hp⟩; refine ⟨Cp + 2, dp + 1, by omega, fun v => ?_⟩
      cases v with
      | pair env y =>
          cases y with
          | list xs =>
              set N := (Val.pair env (.list xs)).size + 1; have hN : 1 ≤ N := by omega
              simp only [PolyProg.eval, PolyProg.steps]
              have hvs : ∀ x ∈ xs, (Val.pair env x).size ≤ (Val.pair env (.list xs)).size := fun x hx => by
                have := Val.mem_size_le_listSize hx; simp [Val.size]; omega
              have hfilt_sz : Val.listSize (xs.filter fun x => (p.eval (.pair env x)).toBool) ≤ Val.listSize xs := by
                clear hp hvs; induction xs with
                | nil => simp [Val.listSize]
                | cons x xs ih =>
                    by_cases hb : (p.eval (.pair env x)).toBool = true
                    · simp only [List.filter_cons, hb, ↓reduceIte, Val.listSize]; omega
                    · simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, Val.listSize]; omega
              have hmap_st := list_sum_map_le xs (fun x => p.steps (.pair env x) + 1) (Cp * N ^ dp + 1)
                fun x hx => Nat.succ_le_succ (le_trans (hp (.pair env x)).2 (poly_mono (hvs x hx)))
              have hxs_N : xs.length ≤ N := by have := Val.listSize_ge_length xs; simp [N, Val.size]; omega
              have hNpow : N ≤ N ^ (dp + 1) := Nat.le_self_pow (by omega) N
              have h1pow : 1 ≤ N ^ (dp + 1) := Nat.one_le_pow _ _ hN
              have hleN : 1 + Val.listSize (xs.filter fun x => (p.eval (.pair env x)).toBool) ≤ N := by
                have : 1 + Val.listSize xs ≤ N := by simp [N, Val.size]; omega
                omega
              have hst1 : (xs.map fun x => p.steps (.pair env x) + 1).sum ≤ Cp * N ^ (dp + 1) + N := by
                have hmul := Nat.mul_le_mul_right (Cp * N ^ dp + 1) hxs_N; rw [Nat.pow_succ]; nlinarith
              change 1 + Val.listSize (xs.filter fun x => (p.eval (.pair env x)).toBool) ≤ (Cp + 2) * N ^ (dp + 1) ∧
                1 + (xs.map fun x => p.steps (.pair env x) + 1).sum ≤ (Cp + 2) * N ^ (dp + 1)
              exact ⟨le_trans hleN (le_trans hNpow (by nlinarith)), by nlinarith⟩
          | _ => simp only [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]; exact poly_triv_pair (by omega) _
      | _ => simp only [PolyProg.eval, PolyProg.steps, Val.size, Val.listSize]; exact poly_triv_pair (by omega) _
  | listFold step init capC capD ihs ihi =>
      rcases ihs with ⟨Cs, ds, hCs, hstep⟩; rcases ihi with ⟨Ci, di, hCi, hinit⟩
      let M := max 1 capD; let K := capC + 4; let C := Ci + Cs * K ^ ds + capC + 3
      let d := max di (max M (ds * M + 1)); refine ⟨C, d, by omega, fun v => ?_⟩
      cases v with
      | pair env y =>
          cases y with
          | list xs =>
              set v0 := Val.pair env (.list xs); set cap := capC * (v0.size + 1) ^ capD; set N := v0.size + 1
              have hN : 1 ≤ N := by omega
              have henv_le : env.size ≤ v0.size := by simp [v0, Val.size]; omega
              have hcap_bound : max 1 cap ≤ (capC + 1) * N ^ M := by
                have h1 : 1 ≤ N ^ M := Nat.one_le_pow _ _ hN
                have h2 : cap ≤ capC * N ^ M :=
                  Nat.mul_le_mul_left capC (Nat.pow_le_pow_right hN (le_max_right _ _))
                exact max_le (by nlinarith) (by nlinarith)
              have hfold_sz : ∀ (acc : Val) (ys : List Val), acc.size ≤ max 1 cap →
                  (ys.foldl (fun a x => Val.clamp cap (step.eval (.pair env (.pair a x)))) acc).size ≤ max 1 cap := by
                intro acc ys hacc; induction ys generalizing acc with
                | nil => exact hacc | cons x ys ih => exact ih _ (Val.clamp_size_le cap _)
              have hfold_st : ∀ (acc : Val) (ys : List Val), acc.size ≤ max 1 cap →
                  (∀ x ∈ ys, x.size ≤ v0.size) →
                  PolyProg.foldSteps step cap env acc ys ≤ ys.length * (Cs * (K * N ^ M) ^ ds + 1) + 1 := by
                intro acc ys hacc hmem; induction ys generalizing acc with
                | nil => simp [PolyProg.foldSteps]
                | cons x ys ih =>
                    have hx := hmem x List.mem_cons_self
                    have harg : (Val.pair env (.pair acc x)).size + 1 ≤ K * N ^ M := by
                      have := Nat.one_le_pow M N hN; have := Nat.le_self_pow (show M ≠ 0 by omega) N
                      have hsz : (Val.pair env (.pair acc x)).size + 1 = env.size + acc.size + x.size + 3 := by
                        simp [Val.size]; omega
                      have hex : env.size + x.size + 3 ≤ 3 * N := by omega
                      dsimp only [K]; nlinarith
                    have hcall := le_trans (hstep _).2 (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left harg ds))
                    have ih' := ih (Val.clamp cap (step.eval (.pair env (.pair acc x))))
                      (Val.clamp_size_le cap _) fun z hz => hmem z (List.mem_cons_of_mem x hz)
                    simp only [PolyProg.foldSteps, List.length_cons, Nat.succ_mul]; omega
              have hxs_N : xs.length ≤ N := by
                have := Val.listSize_ge_length xs; simp [N, v0, Val.size]; omega
              have hmem_v0 : ∀ x ∈ xs, x.size ≤ v0.size := fun x hx => by
                have := Val.mem_size_le_listSize hx; simp [v0, Val.size]; omega
              have hinit_st := le_trans (hinit env).2 (poly_mono henv_le)
              have htot_st := hfold_st (Val.clamp cap (init.eval env)) xs (Val.clamp_size_le cap _) hmem_v0
              have hpow_mul : (K * N ^ M) ^ ds = K ^ ds * N ^ (ds * M) := by
                rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm M ds]
              have hterm : xs.length * (Cs * (K * N ^ M) ^ ds + 1) + 1 ≤ Cs * K ^ ds * N ^ (ds * M + 1) + N + 1 := by
                rw [hpow_mul]; have := Nat.mul_le_mul_right (Cs * (K ^ ds * N ^ (ds * M)) + 1) hxs_N
                rw [Nat.pow_succ] at *; nlinarith
              have hNd1 : N ^ (ds * M + 1) ≤ N ^ d :=
                Nat.pow_le_pow_right hN (le_trans (le_max_right _ _) (le_max_right di _))
              have hNdi : N ^ di ≤ N ^ d := Nat.pow_le_pow_right hN (le_max_left di _)
              have hNM : N ^ M ≤ N ^ d :=
                Nat.pow_le_pow_right hN (le_trans (le_max_left M _) (le_max_right di _))
              have hN1 := le_trans (Nat.le_self_pow (by omega) N) hNM
              have h1d := Nat.one_le_pow d N hN
              constructor
              · have hsz := hfold_sz (Val.clamp cap (init.eval env)) xs (Val.clamp_size_le cap _)
                exact le_trans hsz (le_trans (le_trans hcap_bound (Nat.mul_le_mul_left _ hNM))
                  (Nat.mul_le_mul_right _ (by dsimp only [C]; omega)))
              · dsimp only [v0]; simp only [PolyProg.steps]
                have h1 := le_trans hinit_st (Nat.mul_le_mul_left Ci hNdi)
                have h2 := Nat.mul_le_mul_left (Cs * K ^ ds) hNd1
                dsimp only [C]; nlinarith
          | _ => simp only [PolyProg.eval, PolyProg.steps, Val.size]; exact poly_triv_pair (by dsimp only [C]; omega) _
      | _ => simp only [PolyProg.eval, PolyProg.steps, Val.size]; exact poly_triv_pair (by dsimp only [C]; omega) _

/-! ### Value Codecs and Composable Polynomial-Time Combinators -/

/-- Encoding of a type `α` into `Val` equipped with a left-inverse decoder. -/
structure ValCodec (α : Type) where
  encode : α → Val
  decode : Val → Option α
  encode_decode : ∀ x : α, decode (encode x) = some x

/-- Every `ValCodec` encoder is injective. -/
theorem ValCodec.encode_injective {α : Type} (c : ValCodec α) : Function.Injective c.encode := by
  intro x y h
  have hx := c.encode_decode x
  have hy := c.encode_decode y
  rw [h, hy] at hx
  exact (Option.some.inj hx).symm

/-- Constructive witness that `f : α → β` is computable by a `PolyProg` over `ca` and `cb`. -/
structure PolyTime {α β : Type} (ca : ValCodec α) (cb : ValCodec β) (f : α → β) : Type where
  prog : PolyProg
  spec : ∀ x : α, prog.eval (ca.encode x) = cb.encode (f x)

/-- Every `PolyTime` witness enjoys polynomial output-size and step-count bounds via
`polyProg_poly_time`. -/
theorem PolyTime.poly_bound {α β : Type} {ca : ValCodec α} {cb : ValCodec β} {f : α → β}
    (h : PolyTime ca cb f) :
    ∃ C d : Nat, 1 ≤ C ∧ ∀ x : α,
      (cb.encode (f x)).size ≤ C * ((ca.encode x).size + 1) ^ d ∧
      h.prog.steps (ca.encode x) ≤ C * ((ca.encode x).size + 1) ^ d := by
  rcases polyProg_poly_time h.prog with ⟨C, d, hC, hb⟩
  refine ⟨C, d, hC, fun x => ?_⟩
  have hx := hb (ca.encode x)
  rw [h.spec x] at hx
  exact hx

/-- Identity codec on raw `Val`. -/
def codecVal : ValCodec Val where
  encode := id
  decode := some
  encode_decode _ := rfl

/-- Codec for `Unit` (represented as `.bool false`). -/
def codecUnit : ValCodec Unit where
  encode _ := .bool false
  decode _ := some ()
  encode_decode _ := rfl

/-- Codec for `Bool`. -/
def codecBool : ValCodec Bool where
  encode := .bool
  decode | .bool b => some b | _ => none
  encode_decode _ := rfl

/-- Binary integer codec for `Nat` (`.nat n`, `Val.size = Nat.log2 n + 1`). -/
def codecNat : ValCodec Nat where
  encode := .nat
  decode | .nat n => some n | _ => none
  encode_decode _ := rfl

/-- Unary integer codec for `Nat` (`List.replicate n (.bool false)`), ensuring `n < size`. -/
def codecUnaryNat : ValCodec Nat where
  encode n := .list (List.replicate n (.bool false))
  decode | .list xs => some xs.length | _ => none
  encode_decode n := by simp

/-- Size of a unary-encoded `Nat` equals `n + 1`. -/
theorem codecUnaryNat_size (n : Nat) : (codecUnaryNat.encode n).size = 1 + n := by
  have hrep : Val.listSize (List.replicate n (.bool false)) = n := by
    induction n with
    | zero => simp [Val.listSize]
    | succ _ ih => simp [List.replicate_succ, Val.listSize, Val.size, ih]; omega
  simp [codecUnaryNat, Val.size, hrep]

/-- Product codec for `α × β`. -/
def codecProd {α β : Type} (ca : ValCodec α) (cb : ValCodec β) : ValCodec (α × β) where
  encode p := .pair (ca.encode p.1) (cb.encode p.2)
  decode
    | .pair a b => match ca.decode a, cb.decode b with | some x, some y => some (x, y) | _, _ => none
    | _ => none
  encode_decode p := by simp [ca.encode_decode, cb.encode_decode]

/-- Helper decoding a `List Val` elementwise under `ValCodec α`. -/
def decodeListWith {α : Type} (ca : ValCodec α) : List Val → Option (List α)
  | [] => some []
  | v :: vs =>
      match ca.decode v, decodeListWith ca vs with
      | some x, some xs => some (x :: xs)
      | _, _ => none

private theorem decodeListWith_map_encode {α : Type} (ca : ValCodec α) (xs : List α) :
    decodeListWith ca (xs.map ca.encode) = some xs := by
  induction xs with
  | nil => simp [decodeListWith]
  | cons x xs ih => simp [decodeListWith, ca.encode_decode, ih]

/-- List codec for `List α`. -/
def codecList {α : Type} (ca : ValCodec α) : ValCodec (List α) where
  encode xs := .list (xs.map ca.encode)
  decode
    | .list vs => decodeListWith ca vs
    | _ => none
  encode_decode xs := decodeListWith_map_encode ca xs

/-- Length of an encoded list is bounded strictly by its `Val.size`. -/
theorem codecList_length_lt_size {α : Type} (ca : ValCodec α) (xs : List α) :
    xs.length < ((codecList ca).encode xs).size := by
  have h1 := Val.listSize_ge_length (xs.map ca.encode)
  rw [List.length_map] at h1
  simp only [codecList, Val.size]
  omega

/-- Option codec for `Option α`. -/
def codecOption {α : Type} (ca : ValCodec α) : ValCodec (Option α) where
  encode
    | none => .pair (.bool false) (.bool false)
    | some x => .pair (.bool true) (ca.encode x)
  decode
    | .pair (.bool false) _ => some none
    | .pair (.bool true) v => (ca.decode v).map some
    | _ => none
  encode_decode x := by
    cases x with
    | none => rfl
    | some a => simp [ca.encode_decode]

/-- Bounded finite index codec for `Fin n`. -/
def codecFin (n : Nat) : ValCodec (Fin n) where
  encode i := .nat i.val
  decode
    | .nat k => if hk : k < n then some ⟨k, hk⟩ else none
    | _ => none
  encode_decode i := by simp [i.isLt]

/-- Identity `PolyTime` function. -/
def polyTime_id {α : Type} (ca : ValCodec α) : PolyTime ca ca id := ⟨.id, fun _ => rfl⟩

/-- Constant `PolyTime` function. -/
def polyTime_const {α β : Type} (ca : ValCodec α) (cb : ValCodec β) (y : β) : PolyTime ca cb (fun _ => y) :=
  ⟨.const (cb.encode y), fun _ => rfl⟩

/-- Composition of `PolyTime` functions. -/
def polyTime_comp {α β γ : Type} {ca : ValCodec α} {cb : ValCodec β} {cc : ValCodec γ}
    {f : β → γ} {g : α → β} (hf : PolyTime cb cc f) (hg : PolyTime ca cb g) :
    PolyTime ca cc (fun x => f (g x)) :=
  ⟨.comp hf.prog hg.prog, fun x => by simp [PolyProg.eval, hg.spec, hf.spec]⟩

/-- Pairing of two `PolyTime` functions. -/
def polyTime_pair {α β γ : Type} {ca : ValCodec α} {cb : ValCodec β} {cc : ValCodec γ}
    {f : α → β} {g : α → γ} (hf : PolyTime ca cb f) (hg : PolyTime ca cc g) :
    PolyTime ca (codecProd cb cc) (fun x => (f x, g x)) :=
  ⟨.pair hf.prog hg.prog, fun x => by simp [PolyProg.eval, codecProd, hf.spec, hg.spec]⟩

/-- First projection composed with a `PolyTime` map into a product. -/
def polyTime_fst {α β γ : Type} {ca : ValCodec α} {cb : ValCodec β} {cc : ValCodec γ}
    {f : α → β × γ} (hf : PolyTime ca (codecProd cb cc) f) : PolyTime ca cb (fun x => (f x).1) :=
  ⟨.comp .fst hf.prog, fun x => by simp [PolyProg.eval, hf.spec, codecProd, Val.fst]⟩

/-- Second projection composed with a `PolyTime` map into a product. -/
def polyTime_snd {α β γ : Type} {ca : ValCodec α} {cb : ValCodec β} {cc : ValCodec γ}
    {f : α → β × γ} (hf : PolyTime ca (codecProd cb cc) f) : PolyTime ca cc (fun x => (f x).2) :=
  ⟨.comp .snd hf.prog, fun x => by simp [PolyProg.eval, hf.spec, codecProd, Val.snd]⟩

/-- Conditional `if-then-else` combinator for `PolyTime` functions. -/
def polyTime_ite {α β : Type} {ca : ValCodec α} {cb : ValCodec β}
    {c : α → Bool} {t f : α → β} (hc : PolyTime ca codecBool c) (ht : PolyTime ca cb t) (hf : PolyTime ca cb f) :
    PolyTime ca cb (fun x => if c x then t x else f x) where
  prog := .ite hc.prog ht.prog hf.prog
  spec x := by simp only [PolyProg.eval, hc.spec, codecBool, Val.toBool]; split_ifs <;> simp [ht.spec, hf.spec]

/-- Boolean negation in `PolyTime`. -/
def polyTime_boolNot {α : Type} {ca : ValCodec α} {f : α → Bool}
    (hf : PolyTime ca codecBool f) : PolyTime ca codecBool (fun x => !f x) :=
  let h := polyTime_ite hf (polyTime_const ca codecBool false) (polyTime_const ca codecBool true)
  ⟨h.prog, fun x => by simpa [Bool.not_eq_true'] using h.spec x⟩

/-- Boolean conjunction in `PolyTime`. -/
def polyTime_boolAnd {α : Type} {ca : ValCodec α} {f g : α → Bool}
    (hf : PolyTime ca codecBool f) (hg : PolyTime ca codecBool g) : PolyTime ca codecBool (fun x => f x && g x) :=
  let h := polyTime_ite hf hg (polyTime_const ca codecBool false)
  ⟨h.prog, fun x => by have hs := h.spec x; cases hfx : f x <;> simp_all⟩

/-- Boolean disjunction in `PolyTime`. -/
def polyTime_boolOr {α : Type} {ca : ValCodec α} {f g : α → Bool}
    (hf : PolyTime ca codecBool f) (hg : PolyTime ca codecBool g) : PolyTime ca codecBool (fun x => f x || g x) :=
  let h := polyTime_ite hf (polyTime_const ca codecBool true) hg
  ⟨h.prog, fun x => by have hs := h.spec x; cases hfx : f x <;> simp_all⟩

/-- Boolean `xor` in `PolyTime`. -/
def polyTime_boolXor {α : Type} {ca : ValCodec α} {f g : α → Bool}
    (hf : PolyTime ca codecBool f) (hg : PolyTime ca codecBool g) :
    PolyTime ca codecBool (fun x => xor (f x) (g x)) :=
  let h := polyTime_ite hf (polyTime_boolNot hg) hg
  ⟨h.prog, fun x => by have hs := h.spec x; cases hfx : f x <;> cases hgx : g x <;> simp_all⟩

/-- Decidable equality in `PolyTime` for any `ValCodec`-encoded type. -/
def polyTime_eq {α β : Type} {ca : ValCodec α} {cb : ValCodec β} [DecidableEq β]
    {f g : α → β} (hf : PolyTime ca cb f) (hg : PolyTime ca cb g) :
    PolyTime ca codecBool (fun x => decide (f x = g x)) where
  prog := .comp .eqVal (.pair hf.prog hg.prog)
  spec x := by
    simp only [PolyProg.eval, hf.spec, hg.spec, codecBool, cb.encode_injective.eq_iff]

private def polyTime_natBin {α : Type} {ca : ValCodec α} (op : PolyProg) (fn : Nat → Nat → Nat)
    (hop : ∀ m n : Nat, op.eval (.pair (.nat m) (.nat n)) = .nat (fn m n))
    {f g : α → Nat} (hf : PolyTime ca codecNat f) (hg : PolyTime ca codecNat g) :
    PolyTime ca codecNat (fun x => fn (f x) (g x)) :=
  ⟨.comp op (.pair hf.prog hg.prog), fun x => by simp [PolyProg.eval, hf.spec, hg.spec, codecNat, hop]⟩

private def polyTime_natCmp {α : Type} {ca : ValCodec α} (op : PolyProg) (fn : Nat → Nat → Bool)
    (hop : ∀ m n : Nat, op.eval (.pair (.nat m) (.nat n)) = .bool (fn m n))
    {f g : α → Nat} (hf : PolyTime ca codecNat f) (hg : PolyTime ca codecNat g) :
    PolyTime ca codecBool (fun x => fn (f x) (g x)) :=
  ⟨.comp op (.pair hf.prog hg.prog), fun x => by simp [PolyProg.eval, hf.spec, hg.spec, codecNat, codecBool, hop]⟩

/-- Binary natural addition in `PolyTime`. -/
def polyTime_natAdd {α : Type} {ca : ValCodec α} {f g : α → Nat} :=
  @polyTime_natBin α ca .natAdd (· + ·) (fun _ _ => rfl) f g

/-- Binary natural subtraction in `PolyTime`. -/
def polyTime_natSub {α : Type} {ca : ValCodec α} {f g : α → Nat} :=
  @polyTime_natBin α ca .natSub (· - ·) (fun _ _ => rfl) f g

/-- Binary natural multiplication in `PolyTime`. -/
def polyTime_natMul {α : Type} {ca : ValCodec α} {f g : α → Nat} :=
  @polyTime_natBin α ca .natMul (· * ·) (fun _ _ => rfl) f g

/-- Binary natural division in `PolyTime`. -/
def polyTime_natDiv {α : Type} {ca : ValCodec α} {f g : α → Nat} :=
  @polyTime_natBin α ca .natDiv (· / ·) (fun _ _ => rfl) f g

/-- Binary natural modulo in `PolyTime`. -/
def polyTime_natMod {α : Type} {ca : ValCodec α} {f g : α → Nat} :=
  @polyTime_natBin α ca .natMod (· % ·) (fun _ _ => rfl) f g

/-- Binary natural `≤` comparison in `PolyTime`. -/
def polyTime_natLe {α : Type} {ca : ValCodec α} {f g : α → Nat} :=
  @polyTime_natCmp α ca .natLe (fun m n => decide (m ≤ n)) (fun _ _ => rfl) f g

/-- Binary natural `<` comparison in `PolyTime`. -/
def polyTime_natLt {α : Type} {ca : ValCodec α} {f g : α → Nat} :=
  @polyTime_natCmp α ca .natLt (fun m n => decide (m < n)) (fun _ _ => rfl) f g

/-- Natural `min` in `PolyTime`. -/
def polyTime_natMin {α : Type} {ca : ValCodec α} {f g : α → Nat}
    (hf : PolyTime ca codecNat f) (hg : PolyTime ca codecNat g) :
    PolyTime ca codecNat (fun x => min (f x) (g x)) :=
  let h := polyTime_ite (polyTime_natLe hf hg) hf hg
  ⟨h.prog, fun x => by
    have hs := h.spec x
    rw [hs]
    congr 1
    by_cases hle : f x ≤ g x
    · simp [hle]
    · simp [hle, Nat.min_eq_right (Nat.le_of_not_ge hle)]⟩

/-- Natural `max` in `PolyTime`. -/
def polyTime_natMax {α : Type} {ca : ValCodec α} {f g : α → Nat}
    (hf : PolyTime ca codecNat f) (hg : PolyTime ca codecNat g) :
    PolyTime ca codecNat (fun x => max (f x) (g x)) :=
  let h := polyTime_ite (polyTime_natLe hf hg) hg hf
  ⟨h.prog, fun x => by
    have hs := h.spec x
    rw [hs]
    congr 1
    by_cases hle : f x ≤ g x
    · simp [hle]
    · simp [hle, Nat.max_eq_left (Nat.le_of_not_ge hle)]⟩

/-- `List.cons` in `PolyTime`. -/
def polyTime_listCons {α β : Type} {ca : ValCodec α} {cb : ValCodec β}
    {f : α → β} {g : α → List β} (hf : PolyTime ca cb f) (hg : PolyTime ca (codecList cb) g) :
    PolyTime ca (codecList cb) (fun x => f x :: g x) where
  prog := .comp .listCons (.pair hf.prog hg.prog)
  spec x := by simp [PolyProg.eval, hf.spec, hg.spec, codecList]

/-- `List.isEmpty` in `PolyTime`. -/
def polyTime_listNull {α β : Type} {ca : ValCodec α} {cb : ValCodec β}
    {g : α → List β} (hg : PolyTime ca (codecList cb) g) :
    PolyTime ca codecBool (fun x => (g x).isEmpty) where
  prog := .comp .listNull hg.prog
  spec x := by
    simp only [PolyProg.eval, hg.spec, codecList, codecBool]
    cases g x <;> simp

/-- `List.length` in `PolyTime`. -/
def polyTime_listLen {α β : Type} {ca : ValCodec α} {cb : ValCodec β}
    {g : α → List β} (hg : PolyTime ca (codecList cb) g) :
    PolyTime ca codecNat (fun x => (g x).length) where
  prog := .comp .listLen hg.prog
  spec x := by simp [PolyProg.eval, hg.spec, codecList, codecNat]

/-- `List.append` in `PolyTime`. -/
def polyTime_listAppend {α β : Type} {ca : ValCodec α} {cb : ValCodec β}
    {f g : α → List β} (hf : PolyTime ca (codecList cb) f) (hg : PolyTime ca (codecList cb) g) :
    PolyTime ca (codecList cb) (fun x => f x ++ g x) where
  prog := .comp .listAppend (.pair hf.prog hg.prog)
  spec x := by simp [PolyProg.eval, hf.spec, hg.spec, codecList, List.map_append]

/-- `List.getD` in `PolyTime` (using `d` if index is out of range). -/
def polyTime_listGetD {α β : Type} {ca : ValCodec α} {cb : ValCodec β}
    {g : α → List β} {idx : α → Nat} (d : β)
    (hg : PolyTime ca (codecList cb) g) (hi : PolyTime ca codecNat idx) :
    PolyTime ca cb (fun x => (g x).getD (idx x) d) where
  prog := .ite (polyTime_natLt hi (polyTime_listLen hg)).prog
    (.comp .listGet (.pair hg.prog hi.prog)) (.const (cb.encode d))
  spec x := by
    simp only [PolyProg.eval, (polyTime_natLt hi (polyTime_listLen hg)).spec,
      codecBool, Val.toBool, hg.spec, hi.spec, codecList, codecNat]
    by_cases hk : idx x < (g x).length
    · have h1 : idx x < ((g x).map cb.encode).length := by simpa using hk
      simp only [hk, decide_true, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hk]; simp
    · simp [hk]

/-- `List.set` in `PolyTime`. -/
def polyTime_listSet {α β : Type} {ca : ValCodec α} {cb : ValCodec β}
    {g : α → List β} {idx : α → Nat} {v : α → β}
    (hg : PolyTime ca (codecList cb) g) (hi : PolyTime ca codecNat idx) (hv : PolyTime ca cb v) :
    PolyTime ca (codecList cb) (fun x => (g x).set (idx x) (v x)) where
  prog := .comp .listSet (.pair hg.prog (.pair hi.prog hv.prog))
  spec x := by simp [PolyProg.eval, hg.spec, hi.spec, hv.spec, codecList, codecNat, List.map_set]

/-- Map a `PolyTime` function over a `PolyTime`-computable list. -/
def polyTime_listMap {γ α β : Type} {cg : ValCodec γ} {ca : ValCodec α} {cb : ValCodec β}
    {g : γ → List α} {f : γ → α → β}
    (hg : PolyTime cg (codecList ca) g)
    (hf : PolyTime (codecProd cg ca) cb (fun p => f p.1 p.2)) :
    PolyTime cg (codecList cb) (fun e => (g e).map (f e)) where
  prog := .comp (.listMap hf.prog) (.pair .id hg.prog)
  spec e := by
    simp only [PolyProg.eval, hg.spec, codecList, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    exact hf.spec (e, a)

/-- Filter a `PolyTime`-computable list by a `PolyTime` predicate. -/
def polyTime_listFilter {γ α : Type} {cg : ValCodec γ} {ca : ValCodec α}
    {g : γ → List α} {p : γ → α → Bool}
    (hg : PolyTime cg (codecList ca) g)
    (hp : PolyTime (codecProd cg ca) codecBool (fun q => p q.1 q.2)) :
    PolyTime cg (codecList ca) (fun e => (g e).filter (p e)) where
  prog := .comp (.listFilter hp.prog) (.pair .id hg.prog)
  spec e := by
    simp only [PolyProg.eval, hg.spec, codecList]
    congr 1
    induction g e with
    | nil => simp
    | cons a xs ih =>
        have hpa : (hp.prog.eval (.pair (cg.encode e) (ca.encode a))).toBool = p e a := by
          have hs := hp.spec (e, a)
          simp only [codecProd] at hs
          rw [hs]
          rfl
        simp only [List.map_cons, List.filter_cons, hpa]
        split_ifs <;> simp [ih]

/-- Extract the underlying `Option` payload using a fallback `d : β`. -/
def polyTime_optionGetD {α β : Type} {ca : ValCodec α} {cb : ValCodec β}
    (d : β) {f : α → Option β} (hf : PolyTime ca (codecOption cb) f) :
    PolyTime ca cb (fun x => (f x).getD d) where
  prog := .ite (.comp .fst hf.prog) (.comp .snd hf.prog) (.const (cb.encode d))
  spec x := by
    simp only [PolyProg.eval, hf.spec]
    cases f x with
    | none => simp [codecOption, Val.fst, Val.toBool]
    | some y => simp [codecOption, Val.fst, Val.snd, Val.toBool]

/-- Exact polynomially-bounded `List.foldl` combinator (when every prefix state stays below cap). -/
def polyTime_listFoldExact {γ α σ : Type} {cg : ValCodec γ} {ca : ValCodec α} {cs : ValCodec σ}
    (capC capD : Nat) {g : γ → List α} {initFn : γ → σ} {stepFn : γ → σ → α → σ}
    (hg : PolyTime cg (codecList ca) g) (hinit : PolyTime cg cs initFn)
    (hstep : PolyTime (codecProd cg (codecProd cs ca)) cs (fun p => stepFn p.1 p.2.1 p.2.2))
    (hbound : ∀ (e : γ) (pref : List α), pref <+: g e →
      (cs.encode (pref.foldl (stepFn e) (initFn e))).size ≤
        capC * ((Val.pair (cg.encode e) ((codecList ca).encode (g e))).size + 1) ^ capD) :
    PolyTime cg cs (fun e => (g e).foldl (stepFn e) (initFn e)) where
  prog := .comp (.listFold hstep.prog hinit.prog capC capD) (.pair .id hg.prog)
  spec e := by
    set cap := capC * ((Val.pair (cg.encode e) ((codecList ca).encode (g e))).size + 1) ^ capD
    have hinit_le : (cs.encode (initFn e)).size ≤ cap := hbound e [] List.nil_prefix
    have hclamp0 : Val.clamp cap (hinit.prog.eval (cg.encode e)) = cs.encode (initFn e) := by
      dsimp only [Val.clamp]; rw [hinit.spec e]; simp [hinit_le]
    have hfold : ∀ (pref ys : List α), pref ++ ys = g e →
        ((ys.map ca.encode).foldl
          (fun acc v => Val.clamp cap (hstep.prog.eval (.pair (cg.encode e) (.pair acc v))))
          (cs.encode (pref.foldl (stepFn e) (initFn e)))) =
            cs.encode ((pref ++ ys).foldl (stepFn e) (initFn e)) := by
      intro pref ys hsplit; induction ys generalizing pref with
      | nil => simp
      | cons y ys ih =>
          have hsz := hbound e (pref ++ [y]) ⟨ys, by simpa [List.append_assoc] using hsplit⟩
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hsz
          change (cs.encode (stepFn e (pref.foldl (stepFn e) (initFn e)) y)).size ≤ cap at hsz
          have hs := hstep.spec (e, (pref.foldl (stepFn e) (initFn e), y)); simp only [codecProd] at hs
          have hclamp : Val.clamp cap (hstep.prog.eval (.pair (cg.encode e)
              (.pair (cs.encode (pref.foldl (stepFn e) (initFn e))) (ca.encode y)))) =
              cs.encode (stepFn e (pref.foldl (stepFn e) (initFn e)) y) := by
            dsimp only [Val.clamp]; rw [hs]; simp [hsz]
          have hrec := ih (pref ++ [y]) (by simpa [List.append_assoc] using hsplit)
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hrec
          simp only [List.map_cons, List.foldl_cons, hclamp]; rw [hrec]; simp
    simp only [PolyProg.eval, hg.spec]
    change ((g e).map ca.encode).foldl
      (fun acc v => Val.clamp cap (hstep.prog.eval (.pair (cg.encode e) (.pair acc v))))
      (Val.clamp cap (hinit.prog.eval (cg.encode e))) = _
    rw [hclamp0]; simpa using hfold [] (g e) rfl

/-- Exact polynomially-bounded `List.range` generation. -/
def polyTime_rangeBounded {γ : Type} {cg : ValCodec γ} (capC capD : Nat)
    {boundFn : γ → Nat} (hb : PolyTime cg codecNat boundFn)
    (hcap : ∀ e : γ, boundFn e ≤ capC * ((cg.encode e).size + 1) ^ capD) :
    PolyTime cg (codecList codecNat) (fun e => List.range (boundFn e)) where
  prog := .comp (.rangeBounded capC capD) (.pair .id hb.prog)
  spec e := by
    have hmin : min (boundFn e) (capC * ((cg.encode e).size + 1) ^ capD) = boundFn e :=
      min_eq_left (hcap e)
    simp [PolyProg.eval, hb.spec, codecNat, codecList, hmin]

private theorem foldl_append_eq {α : Type} (acc : List α) (ms : List (List α)) :
    ms.foldl (fun a b => a ++ b) acc = acc ++ ms.flatten := by
  induction ms generalizing acc with
  | nil => simp
  | cons l ms ih => simp [ih, List.append_assoc]

private theorem foldl_add_eq (acc : Nat) (ls : List Nat) :
    ls.foldl (fun a b => a + b) acc = acc + ls.sum := by
  induction ls generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- Flatten a `PolyTime`-computable list of lists in `PolyTime`. -/
def polyTime_listFlatten {γ α : Type} {cg : ValCodec γ} {ca : ValCodec α}
    {g : γ → List (List α)} (hg : PolyTime cg (codecList (codecList ca)) g) :
    PolyTime cg (codecList ca) (fun e => (g e).flatten) :=
  let hinit := polyTime_const cg (codecList ca) ([] : List α)
  let hstep := polyTime_listAppend
    (polyTime_fst (polyTime_snd (polyTime_id (codecProd cg (codecProd (codecList ca) (codecList ca))))))
    (polyTime_snd (polyTime_snd (polyTime_id _)))
  let hfold := polyTime_listFoldExact 1 1 hg hinit hstep fun e pref hpref => by
    rw [foldl_append_eq, List.nil_append]
    have hsz_pref : ∀ (p : List (List α)),
        Val.listSize (p.flatten.map ca.encode) ≤ Val.listSize (p.map (codecList ca).encode) := by
      intro p; induction p with
      | nil => simp [Val.listSize]
      | cons l ls ih =>
          dsimp only [codecList] at ih ⊢
          simp only [List.flatten_cons, List.map_append, Val.listSize_append, List.map_cons, Val.listSize, Val.size]
          omega
    rcases hpref with ⟨q, hq⟩
    have hle : Val.listSize (pref.flatten.map ca.encode) ≤ Val.listSize ((g e).map (codecList ca).encode) := by
      rw [← hq, List.map_append, Val.listSize_append]; exact le_trans (hsz_pref pref) (Nat.le_add_right _ _)
    dsimp only [codecList] at hle ⊢; simp only [Val.size, Nat.one_mul, Nat.pow_one]; omega
  ⟨hfold.prog, fun e => by simpa [foldl_append_eq] using hfold.spec e⟩

/-- `List.flatMap` in `PolyTime`. -/
def polyTime_listFlatMap {γ α β : Type} {cg : ValCodec γ} {ca : ValCodec α} {cb : ValCodec β}
    {g : γ → List α} {f : γ → α → List β}
    (hg : PolyTime cg (codecList ca) g)
    (hf : PolyTime (codecProd cg ca) (codecList cb) (fun p => f p.1 p.2)) :
    PolyTime cg (codecList cb) (fun e => (g e).flatMap (f e)) :=
  polyTime_listFlatten (polyTime_listMap hg hf)

/-- Sum a `PolyTime`-computable `List Nat` in `PolyTime`. -/
def polyTime_listSum {γ : Type} {cg : ValCodec γ} {g : γ → List Nat}
    (hg : PolyTime cg (codecList codecNat) g) : PolyTime cg codecNat (fun e => (g e).sum) :=
  let hinit := polyTime_const cg codecNat (0 : Nat)
  let hstep := polyTime_natAdd
    (polyTime_fst (polyTime_snd (polyTime_id (codecProd cg (codecProd codecNat codecNat)))))
    (polyTime_snd (polyTime_snd (polyTime_id _)))
  have hlog_bound : ∀ (ns : List Nat), Nat.log2 ns.sum + 1 ≤ 3 * (Val.listSize (ns.map Val.nat) + 2) := by
    intro ns; set B := Val.listSize (ns.map Val.nat)
    have hall : ∀ x ∈ ns, x ≤ 2 ^ B := fun x hx => by
      have hx_mem : Val.nat x ∈ ns.map Val.nat := List.mem_map.mpr ⟨x, hx, rfl⟩
      have hsz := Val.mem_size_le_listSize hx_mem
      have hlog : Nat.log2 x + 1 ≤ B := by simpa [B, Val.size] using hsz
      have hlt : x < 2 ^ (Nat.log2 x + 1) := by rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) x
      exact (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hlog)).le
    have hsum_le : ns.sum ≤ ns.length * 2 ^ B := by simpa using list_sum_map_le ns id (2 ^ B) hall
    have hlen_le : ns.length ≤ B := by simpa [B] using Val.listSize_ge_length (ns.map Val.nat)
    have hlen_pow : ns.length ≤ 2 ^ B := le_trans hlen_le (Nat.lt_pow_self (by decide : 1 < 2)).le
    have htot : ns.sum ≤ 2 ^ (2 * B) :=
      le_trans (le_trans hsum_le (Nat.mul_le_mul_right _ hlen_pow)) (by rw [← Nat.pow_add, Nat.two_mul])
    have hlog2 : Nat.log2 ns.sum ≤ 2 * B := by
      rw [Nat.log2_eq_log_two]; rcases Nat.eq_zero_or_pos ns.sum with h0 | hpos
      · simp [h0]
      · exact (Nat.log_mono_right htot).trans (by simp [Nat.log_pow])
    have _ := hlog2; omega
  let hfold_sum := polyTime_listFoldExact 3 1 hg hinit hstep fun e pref hpref => by
    rw [foldl_add_eq, Nat.zero_add]; rcases hpref with ⟨q, hq⟩
    have hsub : pref.sum ≤ (g e).sum := by rw [← hq, List.sum_append]; exact Nat.le_add_right _ _
    have hlog_mono : Nat.log2 pref.sum + 1 ≤ Nat.log2 (g e).sum + 1 := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.succ_le_succ (Nat.log_mono_right hsub)
    have hB := le_trans hlog_mono (hlog_bound (g e))
    simp only [codecNat, codecList, Val.size, Nat.pow_one] at hB ⊢; omega
  ⟨hfold_sum.prog, fun e => by simpa [foldl_add_eq] using hfold_sum.spec e⟩

/-- Existential quantifier over a `PolyTime`-computable list. -/
def polyTime_listAny {γ α : Type} {cg : ValCodec γ} {ca : ValCodec α} {g : γ → List α} {p : γ → α → Bool}
    (hg : PolyTime cg (codecList ca) g) (hp : PolyTime (codecProd cg ca) codecBool (fun q => p q.1 q.2)) :
    PolyTime cg codecBool (fun e => (g e).any (p e)) :=
  let h := polyTime_boolNot (polyTime_listNull (polyTime_listFilter hg hp))
  ⟨h.prog, fun e => by
    have heq : Bool.not ((g e).filter (p e)).isEmpty = (g e).any (p e) := by
      induction g e with
      | nil => simp | cons a xs ih => simp only [List.filter_cons, List.any_cons]; cases p e a <;> simp [ih]
    simpa [heq] using h.spec e⟩

/-- Universal quantifier over a `PolyTime`-computable list. -/
def polyTime_listAll {γ α : Type} {cg : ValCodec γ} {ca : ValCodec α} {g : γ → List α} {p : γ → α → Bool}
    (hg : PolyTime cg (codecList ca) g) (hp : PolyTime (codecProd cg ca) codecBool (fun q => p q.1 q.2)) :
    PolyTime cg codecBool (fun e => (g e).all (p e)) :=
  let hnot : PolyTime (codecProd cg ca) codecBool (fun q => !(p q.1 q.2)) := polyTime_boolNot hp
  let h := polyTime_listNull (polyTime_listFilter (p := fun q a => !(p q a)) hg hnot)
  ⟨h.prog, fun e => by
    have heq : ((g e).filter (fun a => !(p e a))).isEmpty = (g e).all (p e) := by
      induction g e with
      | nil => simp | cons a xs ih => simp only [List.filter_cons, List.all_cons]; cases p e a <;> simp [ih]
    simpa [heq] using h.spec e⟩

/-- Count elements satisfying a `PolyTime` predicate in a `PolyTime`-computable list. -/
def polyTime_listCountP {γ α : Type} {cg : ValCodec γ} {ca : ValCodec α}
    {g : γ → List α} {p : γ → α → Bool}
    (hg : PolyTime cg (codecList ca) g)
    (hp : PolyTime (codecProd cg ca) codecBool (fun q => p q.1 q.2)) :
    PolyTime cg codecNat (fun e => (g e).countP (p e)) :=
  let h := polyTime_listLen (polyTime_listFilter hg hp)
  ⟨h.prog, fun e => by
    simpa [List.countP_eq_length_filter] using h.spec e⟩

/-- Construct `List.replicate (n e) c` in `PolyTime` under a polynomial bound on `n e`. -/
def polyTime_replicate {γ α : Type} {cg : ValCodec γ} {ca : ValCodec α}
    (capC capD : Nat) (c : α) {boundFn : γ → Nat}
    (hb : PolyTime cg codecNat boundFn)
    (hcap : ∀ e : γ, boundFn e ≤ capC * ((cg.encode e).size + 1) ^ capD) :
    PolyTime cg (codecList ca) (fun e => List.replicate (boundFn e) c) :=
  let hrange := polyTime_rangeBounded capC capD hb hcap
  let hmap := polyTime_listMap (f := fun (_ : γ) (_ : Nat) => c) hrange
    (polyTime_const (codecProd cg codecNat) ca c)
  ⟨hmap.prog, fun e => by
    have hrep : (List.range (boundFn e)).map (fun _ => c) = List.replicate (boundFn e) c := by
      induction boundFn e with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, ih, List.replicate_succ']
    simpa [hrep] using hmap.spec e⟩

/-! ## Section 2: Combinatorial Maximization, `APX`, `PTAS`, and `L`-Reductions -/

/-- Combinatorial maximization problem with polynomially decidable solution validity and
objective value, together with a constructive non-empty candidate generator attaining `OPT`. -/
structure MaxOptProblem : Type 1 where
  Inst : Type
  Sol : Type
  instCodec : ValCodec Inst
  solCodec : ValCodec Sol
  valid : Inst → Sol → Bool
  val : Inst → Sol → Nat
  witnesses : Inst → List Sol
  witnesses_nonempty : ∀ x : Inst, witnesses x ≠ []
  witnesses_complete : ∀ x : Inst, ∀ y : Sol, valid x y = true → y ∈ witnesses x
  witnesses_sound : ∀ x : Inst, ∀ y ∈ witnesses x, valid x y = true
  valid_poly : PolyTime (codecProd instCodec solCodec) codecBool (fun p => valid p.1 p.2)
  val_poly : PolyTime (codecProd instCodec solCodec) codecNat (fun p => val p.1 p.2)

/-- Maximum over a list of candidate solutions starting from accumulator `acc`. -/
private def foldlMaxVal {α : Type} (f : α → Nat) (acc : Nat) : List α → Nat
  | [] => acc
  | y :: ys => foldlMaxVal f (max acc (f y)) ys

private theorem foldlMaxVal_ge_acc {α : Type} (f : α → Nat) (acc : Nat) (ys : List α) :
    acc ≤ foldlMaxVal f acc ys := by
  induction ys generalizing acc with
  | nil => simp [foldlMaxVal]
  | cons y ys ih => exact le_trans (le_max_left _ _) (ih _)

private theorem foldlMaxVal_ge_mem {α : Type} (f : α → Nat) (acc : Nat) {ys : List α} {y : α}
    (hy : y ∈ ys) : f y ≤ foldlMaxVal f acc ys := by
  induction ys generalizing acc with
  | nil => cases hy
  | cons z zs ih =>
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact le_trans (le_max_right _ _) (foldlMaxVal_ge_acc f _ zs)
      · exact ih _ hmem

/-- Exact optimal objective value `OPT_A(x)` for a maximization problem `A` on instance `x`. -/
def MaxOptProblem.optVal (A : MaxOptProblem) (x : A.Inst) : Nat :=
  foldlMaxVal (A.val x) 0 (A.witnesses x)

/-- Every valid solution achieves value at most `A.optVal x`. -/
theorem MaxOptProblem.val_le_optVal (A : MaxOptProblem) {x : A.Inst} {y : A.Sol}
    (hy : A.valid x y = true) : A.val x y ≤ A.optVal x :=
  foldlMaxVal_ge_mem (A.val x) 0 (A.witnesses_complete x y hy)

/-- Helper selecting an argmax element from a non-empty list without classical choice. -/
private def argMaxBy {α : Type} (f : α → Nat) : α → List α → α
  | best, [] => best
  | best, y :: ys => if f best ≤ f y then argMaxBy f y ys else argMaxBy f best ys

private theorem argMaxBy_mem {α : Type} (f : α → Nat) (b : α) (ys : List α) :
    argMaxBy f b ys = b ∨ argMaxBy f b ys ∈ ys := by
  induction ys generalizing b with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
      dsimp only [argMaxBy]; split_ifs
      · rcases ih y with h | h
        · exact Or.inr (by rw [h]; exact List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases ih b with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem argMaxBy_spec {α : Type} (f : α → Nat) (b : α) (ys : List α) :
    f (argMaxBy f b ys) = foldlMaxVal f (f b) ys := by
  induction ys generalizing b with
  | nil => simp [argMaxBy, foldlMaxVal]
  | cons y ys ih =>
      dsimp only [argMaxBy, foldlMaxVal]; split_ifs with h
      · rw [max_eq_right h]; exact ih y
      · rw [max_eq_left (Nat.le_of_not_ge h)]; exact ih b

/-- Constructive attainment of `A.optVal x` by an explicit valid witness. -/
theorem MaxOptProblem.optVal_attained (A : MaxOptProblem) (x : A.Inst) :
    ∃ y : A.Sol, A.valid x y = true ∧ A.val x y = A.optVal x := by
  have hne := A.witnesses_nonempty x
  cases hws : A.witnesses x with
  | nil => exact absurd hws hne
  | cons z zs =>
      refine ⟨argMaxBy (A.val x) z zs, A.witnesses_sound x _ ?_, ?_⟩
      · rw [hws]
        rcases argMaxBy_mem (A.val x) z zs with h | h
        · exact by rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem z h
      · simp only [MaxOptProblem.optVal, hws, foldlMaxVal, Nat.zero_max]; exact argMaxBy_spec (A.val x) z zs

/-- Deterministic polynomial-time `c`-approximation algorithm (`0 < c ≤ 1`) for `A`. -/
structure ConstApprox (A : MaxOptProblem) (c : Rat) : Type where
  c_pos : 0 < c
  c_le_one : c ≤ 1
  alg : A.Inst → A.Sol
  alg_poly : PolyTime A.instCodec A.solCodec alg
  alg_valid : ∀ x : A.Inst, A.valid x (alg x) = true
  alg_ratio : ∀ x : A.Inst, c * (A.optVal x : Rat) ≤ (A.val x (alg x) : Rat)

/-- Membership in `APX`: existence of a rational `c ∈ (0, 1]` and a `ConstApprox A c`. -/
def InAPX (A : MaxOptProblem) : Type := Σ c : Rat, ConstApprox A c

/-- Polynomial-Time Approximation Scheme (`HasPTAS A`): for every `ε ∈ (0, 1)`, a deterministic
polynomial-time `(1 - ε)`-approximation algorithm for `A`. -/
def HasPTAS (A : MaxOptProblem) : Type :=
  ∀ ε : Rat, 0 < ε → ε < 1 → ConstApprox A (1 - ε)

/-- Every problem admitting a `PTAS` lies in `APX` (taking `ε = 1 / 2`). -/
def hasPTAS_implies_inAPX {A : MaxOptProblem} (h : HasPTAS A) : InAPX A :=
  ⟨1 - (1 / 2 : Rat), h (1 / 2) (by norm_num) (by norm_num)⟩

/-- Papadimitriou–Yannakakis `L`-reduction from `A` to `B` with parameters `α, β > 0`:
polynomial-time instance map `f` and solution-pullback map `g` preserving validity, with
`OPT_B(f x) ≤ α * OPT_A(x)` and `OPT_A(x) - val_A(x, g x y) ≤ β * (OPT_B(f x) - val_B(f x, y))`. -/
structure LReduction (A B : MaxOptProblem) (α β : Rat) : Type where
  alpha_pos : 0 < α
  beta_pos : 0 < β
  f : A.Inst → B.Inst
  f_poly : PolyTime A.instCodec B.instCodec f
  g : A.Inst → B.Sol → A.Sol
  g_poly : PolyTime (codecProd A.instCodec B.solCodec) A.solCodec (fun p => g p.1 p.2)
  g_valid : ∀ (x : A.Inst) (y : B.Sol), B.valid (f x) y = true → A.valid x (g x y) = true
  opt_bound : ∀ x : A.Inst, (B.optVal (f x) : Rat) ≤ α * (A.optVal x : Rat)
  gap_bound : ∀ (x : A.Inst) (y : B.Sol), B.valid (f x) y = true →
    (A.optVal x : Rat) - (A.val x (g x y) : Rat) ≤
      β * ((B.optVal (f x) : Rat) - (B.val (f x) y : Rat))

/-- Approximation-Preserving (`AP`) reduction with relative-error blowup factor `γ > 0`. -/
structure APReduction (A B : MaxOptProblem) (γ : Rat) : Type where
  gamma_pos : 0 < γ
  f : A.Inst → B.Inst
  f_poly : PolyTime A.instCodec B.instCodec f
  g : A.Inst → B.Sol → A.Sol
  g_poly : PolyTime (codecProd A.instCodec B.solCodec) A.solCodec (fun p => g p.1 p.2)
  g_valid : ∀ (x : A.Inst) (y : B.Sol), B.valid (f x) y = true → A.valid x (g x y) = true
  ap_bound : ∀ (x : A.Inst) (y : B.Sol) (r : Rat), 0 ≤ r → r ≤ 1 →
    B.valid (f x) y = true →
    (1 - r) * (B.optVal (f x) : Rat) ≤ (B.val (f x) y : Rat) →
    (1 - γ * r) * (A.optVal x : Rat) ≤ (A.val x (g x y) : Rat)

/-- Reflexivity of `L`-reductions with parameters `(1, 1)`. -/
def lReduction_refl (A : MaxOptProblem) : LReduction A A 1 1 where
  alpha_pos := one_pos
  beta_pos := one_pos
  f := id
  f_poly := polyTime_id A.instCodec
  g _ y := y
  g_poly := polyTime_snd (polyTime_id (codecProd A.instCodec A.solCodec))
  g_valid _ _ hy := hy
  opt_bound x := by simp
  gap_bound x y _ := by simp

/-- Transitivity of `L`-reductions: `(α₁, β₁)` composed with `(α₂, β₂)` yields `(α₁ * α₂, β₁ * β₂)`. -/
def lReduction_trans {A B C : MaxOptProblem} {α₁ β₁ α₂ β₂ : Rat}
    (h1 : LReduction A B α₁ β₁) (h2 : LReduction B C α₂ β₂) :
    LReduction A C (α₁ * α₂) (β₁ * β₂) where
  alpha_pos := mul_pos h1.alpha_pos h2.alpha_pos; beta_pos := mul_pos h1.beta_pos h2.beta_pos
  f x := h2.f (h1.f x); f_poly := polyTime_comp h2.f_poly h1.f_poly
  g x z := h1.g x (h2.g (h1.f x) z)
  g_poly := polyTime_comp h1.g_poly (polyTime_pair (polyTime_fst (polyTime_id _))
    (polyTime_comp h2.g_poly (polyTime_pair (polyTime_comp h1.f_poly (polyTime_fst (polyTime_id _)))
      (polyTime_snd (polyTime_id _)))))
  g_valid x z hz := h1.g_valid x _ (h2.g_valid (h1.f x) z hz)
  opt_bound x := by
    have h1x := h1.opt_bound x; have h2x := h2.opt_bound (h1.f x)
    have hm := mul_le_mul_of_nonneg_left h1x h2.alpha_pos.le
    linarith [show α₂ * (α₁ * (A.optVal x : Rat)) = (α₁ * α₂) * (A.optVal x : Rat) by ring]
  gap_bound x z hz := by
    have h1x := h1.gap_bound x _ (h2.g_valid (h1.f x) z hz); have h2x := h2.gap_bound (h1.f x) z hz
    have hm := mul_le_mul_of_nonneg_left h2x h1.beta_pos.le
    linarith [show β₁ * (β₂ * ((C.optVal (h2.f (h1.f x)) : Rat) - (C.val (h2.f (h1.f x)) z : Rat))) =
      (β₁ * β₂) * ((C.optVal (h2.f (h1.f x)) : Rat) - (C.val (h2.f (h1.f x)) z : Rat)) by ring]

/-- Every `L`-reduction `(α, β)` induces an `AP`-reduction with factor `α * β`. -/
def lReduction_to_apReduction {A B : MaxOptProblem} {α β : Rat} (h : LReduction A B α β) :
    APReduction A B (α * β) where
  gamma_pos := mul_pos h.alpha_pos h.beta_pos
  f := h.f; f_poly := h.f_poly; g := h.g; g_poly := h.g_poly; g_valid := h.g_valid
  ap_bound x y r hr0 _ hy hratio := by
    have hopt := h.opt_bound x; have hgap := h.gap_bound x y hy
    have h1 : (B.optVal (h.f x) : Rat) - (B.val (h.f x) y : Rat) ≤ r * (B.optVal (h.f x) : Rat) := by linarith
    have hm := mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left hopt hr0)) h.beta_pos.le
    have heq : β * (r * (α * (A.optVal x : Rat))) = (α * β * r) * (A.optVal x : Rat) := by ring
    linarith

/-- Preservation of constant-factor approximations under `L`-reductions when
`α * β * (1 - c) < 1`: a `c`-approximation for `B` pulls back to a `(1 - α * β * (1 - c))`-
approximation for `A`. -/
def lReduction_preserves_const_approx {A B : MaxOptProblem} {α β c : Rat}
    (h : LReduction A B α β) (hc : ConstApprox B c)
    (hgap_lt : α * β * (1 - c) < 1) :
    ConstApprox A (1 - α * β * (1 - c)) where
  c_pos := by linarith
  c_le_one := by
    have h0 := mul_nonneg (mul_nonneg h.alpha_pos.le h.beta_pos.le) (sub_nonneg.mpr hc.c_le_one)
    linarith
  alg x := h.g x (hc.alg (h.f x))
  alg_poly := polyTime_comp h.g_poly (polyTime_pair (polyTime_id _) (polyTime_comp hc.alg_poly h.f_poly))
  alg_valid x := h.g_valid x _ (hc.alg_valid (h.f x))
  alg_ratio x := (lReduction_to_apReduction h).ap_bound x (hc.alg (h.f x)) (1 - c)
    (sub_nonneg.mpr hc.c_le_one) (by linarith [hc.c_pos]) (hc.alg_valid (h.f x))
    (by dsimp only [lReduction_to_apReduction]; simpa using hc.alg_ratio (h.f x))

/-- Preservation of `PTAS` under arbitrary `AP`-reductions (`ε ↦ ε / max 1 γ`). -/
def apReduction_preserves_ptas {A B : MaxOptProblem} {γ : Rat}
    (h : APReduction A B γ) (hB : HasPTAS B) : HasPTAS A := by
  intro ε hε0 hε1
  set M := max (1 : Rat) γ; have hM1 : 1 ≤ M := le_max_left 1 γ
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1; set ε' := ε / M
  have hε'0 : 0 < ε' := div_pos hε0 hM0; have hε'1 : ε' < 1 := (div_lt_one hM0).mpr (lt_of_lt_of_le hε1 hM1)
  have hcB := hB ε' hε'0 hε'1
  refine ⟨by linarith, by linarith, fun x => h.g x (hcB.alg (h.f x)),
    polyTime_comp h.g_poly (polyTime_pair (polyTime_id _) (polyTime_comp hcB.alg_poly h.f_poly)),
    fun x => h.g_valid x _ (hcB.alg_valid (h.f x)), fun x => ?_⟩
  have hrel := h.ap_bound x (hcB.alg (h.f x)) ε' hε'0.le hε'1.le (hcB.alg_valid (h.f x)) (hcB.alg_ratio (h.f x))
  have hγ_le : γ * ε' ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left ((div_le_one hM0).mpr (le_max_right 1 γ)) hε0.le
    linarith [show γ * (ε / M) = ε * (γ / M) by ring]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hrel

/-- Preservation of `PTAS` under arbitrary `L`-reductions (`ε ↦ ε / max 1 (α * β)`):
every `L`-reduction satisfies `APReduction A B (α * β)`, so a `PTAS` for `B` yields one for `A`. -/
def lReduction_preserves_ptas {A B : MaxOptProblem} {α β : Rat}
    (h : LReduction A B α β) (hB : HasPTAS B) : HasPTAS A :=
  apReduction_preserves_ptas (lReduction_to_apReduction h) hB

/-- Helper extracting the unary-encoded `Nat` from `codecProd codecUnaryNat codecBool`. -/
private def unaryNatBoolFstPoly : PolyTime (codecProd codecUnaryNat codecBool) codecNat (fun p => p.1) where
  prog := .comp .listLen .fst
  spec p := by simp [PolyProg.eval, codecProd, codecUnaryNat, Val.fst, codecNat]

/-- Parameterized two-value gap problem `probGap b0 b1`: `val n false = b0 * n`, `val n true = b1 * n`. -/
def probGap (b0 b1 : Nat) : MaxOptProblem where
  Inst := Nat; Sol := Bool; instCodec := codecUnaryNat; solCodec := codecBool
  valid _ _ := true; val n b := if b then b1 * n else b0 * n; witnesses _ := [false, true]
  witnesses_nonempty _ := by simp
  witnesses_complete _ y _ := by cases y <;> simp
  witnesses_sound _ _ _ := rfl
  valid_poly := polyTime_const _ codecBool true
  val_poly := polyTime_ite (polyTime_snd (polyTime_id (codecProd codecUnaryNat codecBool)))
    (polyTime_natMul (polyTime_const _ codecNat b1) unaryNatBoolFstPoly)
    (polyTime_natMul (polyTime_const _ codecNat b0) unaryNatBoolFstPoly)

/-- Gap maximization problem `probGapA k` (`val n b = if b then k * n else 0`). -/
abbrev probGapA (k : Nat) : MaxOptProblem := probGap 0 k

/-- Companion gap maximization problem `probGapB k` (`val n b = if b then k * n else (k - 1) * n`). -/
abbrev probGapB (k : Nat) : MaxOptProblem := probGap (k - 1) k

private theorem probGap_optVal {b0 b1 : Nat} (hle : b0 ≤ b1) (n : Nat) : (probGap b0 b1).optVal n = b1 * n := by
  have hm : b0 * n ≤ b1 * n := Nat.mul_le_mul_right n hle; simp [MaxOptProblem.optVal, probGap, foldlMaxVal, hm]

/-- **Sharpness of the `L`-reduction constant-factor threshold (Khanna–Motwani–Sudan–Vazirani 1998):**
for every integer `k ≥ 2`, there exist problems `A = probGapA k` and `B = probGapB k` with an exact
`LReduction A B 1 k` and a `ConstApprox B ((k - 1 : Rat) / k)` (sitting right on the boundary
`α * β * (1 - c) = 1`), yet pulling back the `B`-approximation algorithm via `g` produces solution
value `0` on `n = 1` (strictly below `c * OPT_A(1)` for every `c > 0`). -/
def lReduction_const_approx_gap_sharpness (k : Nat) (hk : 2 ≤ k) :
    Σ' (red : LReduction (probGapA k) (probGapB k) 1 (k : Rat))
       (algB : ConstApprox (probGapB k) (((k : Rat) - 1) / (k : Rat))),
      PLift ((1 : Rat) * (k : Rat) * (1 - (((k : Rat) - 1) / (k : Rat))) = 1 ∧
        ∀ c : Rat, 0 < c →
          ((probGapA k).val (1 : Nat) (red.g (1 : Nat) (algB.alg (red.f (1 : Nat)))) : Rat) <
            c * ((probGapA k).optVal (1 : Nat) : Rat)) := by
  have hk_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 0 < k)
  have hk_ne : (k : Rat) ≠ 0 := ne_of_gt hk_pos
  have hsub : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  let red : LReduction (probGapA k) (probGapB k) 1 (k : Rat) :=
    { alpha_pos := one_pos, beta_pos := hk_pos, f := id, f_poly := polyTime_id codecUnaryNat,
      g := fun _ y => y, g_poly := polyTime_snd (polyTime_id (codecProd codecUnaryNat codecBool)),
      g_valid := fun _ _ _ => rfl,
      opt_bound := fun n => by
        change ((probGap (k - 1) k).optVal n : Rat) ≤ 1 * ((probGap 0 k).optVal n : Rat)
        rw [probGap_optVal (Nat.zero_le k) n, probGap_optVal (Nat.sub_le k 1) n]; simp,
      gap_bound := fun n y _ => by
        let m : Nat := n
        change ((probGap 0 k).optVal m : Rat) - ((probGap 0 k).val m y : Rat) ≤
          (k : Rat) * (((probGap (k - 1) k).optVal m : Rat) - ((probGap (k - 1) k).val m y : Rat))
        rw [probGap_optVal (Nat.zero_le k) m, probGap_optVal (Nat.sub_le k 1) m]
        cases y
        · simp only [probGap, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
          exact le_of_eq (by rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_zero, hsub]; ring)
        · simp [probGap] }
  let algB : ConstApprox (probGapB k) (((k : Rat) - 1) / (k : Rat)) :=
    { c_pos := div_pos (by have h2k : (2 : Rat) ≤ (k : Rat) := (by exact_mod_cast hk); linarith) hk_pos,
      c_le_one := (div_le_one hk_pos).mpr (by linarith), alg := fun _ => false,
      alg_poly := polyTime_const codecUnaryNat codecBool false, alg_valid := fun _ => rfl,
      alg_ratio := fun n => by
        let m : Nat := n
        change (((k : Rat) - 1) / (k : Rat)) * ((probGap (k - 1) k).optVal m : Rat) ≤
          ((probGap (k - 1) k).val m false : Rat)
        rw [probGap_optVal (Nat.sub_le k 1) m]; simp only [probGap, Bool.false_eq_true, ↓reduceIte]
        exact le_of_eq (by
          calc (((k : Rat) - 1) / (k : Rat)) * ((k * m : Nat) : Rat)
              = ((((k : Rat) - 1) / (k : Rat)) * (k : Rat)) * (m : Rat) := by rw [Nat.cast_mul]; ring
            _ = ((k : Rat) - 1) * (m : Rat) := by rw [div_mul_cancel₀ _ hk_ne]
            _ = (((k - 1) * m : Nat) : Rat) := by rw [Nat.cast_mul, hsub]) }
  refine ⟨red, algB, ⟨⟨by
    calc (1 : Rat) * (k : Rat) * (1 - ((k : Rat) - 1) / (k : Rat))
        = (k : Rat) - (k : Rat) * (((k : Rat) - 1) / (k : Rat)) := by ring
      _ = (k : Rat) - ((k : Rat) - 1) := by rw [mul_div_cancel₀ _ hk_ne]
      _ = 1 := by ring, fun c hc => ?_⟩⟩⟩
  rw [probGap_optVal (Nat.zero_le k) (1 : Nat)]
  change ((probGap 0 k).val (1 : Nat) false : Rat) < c * ((k * 1 : Nat) : Rat)
  simpa [probGap] using mul_pos hc hk_pos

/-- Membership test `decide (f e ∈ g e)` in `PolyTime` for any `ValCodec` with `DecidableEq`. -/
def polyTime_listMem {γ α : Type} {cg : ValCodec γ} {ca : ValCodec α} [DecidableEq α]
    {f : γ → α} {g : γ → List α} (hf : PolyTime cg ca f) (hg : PolyTime cg (codecList ca) g) :
    PolyTime cg codecBool (fun e => decide (f e ∈ g e)) :=
  let h := polyTime_listAny hg
    (polyTime_eq (polyTime_snd (polyTime_id (codecProd cg ca)))
      (polyTime_comp hf (polyTime_fst (polyTime_id (codecProd cg ca)))))
  ⟨h.prog, fun e => by
    have hs := h.spec e
    have heq : (g e).any (fun a => decide (a = f e)) = decide (f e ∈ g e) := by
      induction g e with
      | nil => simp
      | cons a xs ih =>
          simp only [List.any_cons, List.mem_cons]
          by_cases ha : a = f e
          · subst ha; simp
          · have hne : f e ≠ a := fun h => ha h.symm
            simp [ha, hne, ih]
    rw [heq] at hs
    exact hs⟩

/-- Constructively enumerate all `Bool` lists of length `m`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBoolLists m).map (false :: ·) ++ (allBoolLists m).map (true :: ·)

/-- `allBoolLists m` is always non-empty. -/
theorem allBoolLists_nonempty (m : Nat) : allBoolLists m ≠ [] := by
  induction m with
  | zero => simp [allBoolLists]
  | succ m ih =>
      simp only [allBoolLists, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff]; exact fun h => ih h.1

/-- Membership in `allBoolLists m` is exact equivalence to having length `m`. -/
theorem mem_allBoolLists_iff {m : Nat} {ys : List Bool} : ys ∈ allBoolLists m ↔ ys.length = m := by
  induction m generalizing ys with
  | zero => simp [allBoolLists]
  | succ m ih =>
      simp only [allBoolLists, List.mem_append, List.mem_map]; refine ⟨?_, fun hlen => ?_⟩
      · rintro (⟨zs, hzs, rfl⟩ | ⟨zs, hzs, rfl⟩) <;> simp [ih.mp hzs]
      · cases ys with
        | nil => simp at hlen
        | cons b zs => cases b <;> [left; right] <;> exact ⟨zs, ih.mpr (by simpa using hlen), rfl⟩

/-! ## Section 3: Descriptive Complexity (`MAX SNP₀` and `MAX SNP` Closure) -/

/-- Relational signature of a `MAX SNP₀` optimization class:
fixed input relation arities `inputArities`, existential relation arities `existArities`,
and number `foArity` of quantified first-order variables. -/
structure MaxSNPSig : Type where
  inputArities : List Nat
  existArities : List Nat
  foArity : Nat
  deriving DecidableEq, Inhabited

/-- Encode a tuple `xs : List Nat` into a flat base-`n` index (little-endian). -/
def tupleIndex (n : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + n * tupleIndex n xs

/-- Decode a flat index `t` into a base-`n` tuple of length `r`. -/
def tupleOfIndex (n : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | r + 1, t => (t % n) :: tupleOfIndex n r (t / n)

/-- Length of `tupleOfIndex n r t` is always `r`. -/
theorem tupleOfIndex_length (n r t : Nat) : (tupleOfIndex n r t).length = r := by
  induction r generalizing t with | zero => simp [tupleOfIndex] | succ r ih => simp [tupleOfIndex, ih]

/-- Every entry of `tupleOfIndex n r t` is strictly less than `n` whenever `0 < n`. -/
theorem tupleOfIndex_lt {n : Nat} (hn : 0 < n) (r t : Nat) : ∀ x ∈ tupleOfIndex n r t, x < n := by
  induction r generalizing t with
  | zero => simp [tupleOfIndex]
  | succ r ih =>
      intro x hx; simp only [tupleOfIndex, List.mem_cons] at hx
      rcases hx with rfl | hmem; exact Nat.mod_lt t hn; exact ih (t / n) x hmem

/-- Left inverse: `tupleOfIndex` recovers any tuple whose coordinates are strictly below `n`. -/
theorem tupleOfIndex_tupleIndex (n : Nat) (xs : List Nat) (hxs : ∀ x ∈ xs, x < n) :
    tupleOfIndex n xs.length (tupleIndex n xs) = xs := by
  induction xs with
  | nil => simp [tupleOfIndex, tupleIndex]
  | cons x xs ih =>
      have hx : x < n := hxs x List.mem_cons_self
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
      simp only [List.length_cons, tupleIndex, tupleOfIndex]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hn,
        Nat.div_eq_of_lt hx, Nat.zero_add, ih fun y hy => hxs y (List.mem_cons_of_mem x hy)]

/-- Bounds `tupleIndex n xs < n ^ xs.length` whenever all entries are `< n`. -/
theorem tupleIndex_lt_pow (n : Nat) (xs : List Nat) (hxs : ∀ x ∈ xs, x < n) :
    tupleIndex n xs < n ^ xs.length := by
  induction xs with
  | nil => simp [tupleIndex]
  | cons x xs ih =>
      have hx := hxs x List.mem_cons_self
      have ih' := ih fun y hy => hxs y (List.mem_cons_of_mem x hy)
      simp only [tupleIndex, List.length_cons, Nat.pow_succ']
      calc x + n * tupleIndex n xs < n + n * tupleIndex n xs := by omega
        _ = n * (tupleIndex n xs + 1) := by ring
        _ ≤ n * n ^ xs.length := Nat.mul_le_mul_left n ih'

/-- Inverse in the opposite direction: `tupleIndex n (tupleOfIndex n r t) = t` for `t < n ^ r`. -/
theorem tupleIndex_tupleOfIndex (n r t : Nat) (ht : t < n ^ r) : tupleIndex n (tupleOfIndex n r t) = t := by
  induction r generalizing t with
  | zero => simp only [Nat.pow_zero] at ht; simp [tupleOfIndex, tupleIndex]; omega
  | succ r ih =>
      have hdiv : t / n < n ^ r := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at ht
        · rw [Nat.div_lt_iff_lt_mul hn]; simpa [Nat.pow_succ] using ht
      simp only [tupleOfIndex, tupleIndex, ih (t / n) hdiv]; rw [Nat.add_comm, Nat.div_add_mod]

/-- Total Boolean cells required to encode all existential predicates `S` on universe size `n`. -/
def totalSBits (sig : MaxSNPSig) (n : Nat) : Nat :=
  (sig.existArities.map fun a => n ^ a).sum

/-- Bit offset of existential relation `j` within a flat `List Bool` witness. -/
def existOffset (sig : MaxSNPSig) (j n : Nat) : Nat :=
  ((sig.existArities.take j).map fun a => n ^ a).sum

/-- Finite input structure over `sig`: universe size `univSize` together with one row-major
Boolean table per relation in `sig.inputArities`. -/
structure RelStruct (sig : MaxSNPSig) : Type where
  univSize : Nat
  inputTables : List (List Bool)
  tables_len : inputTables.length = sig.inputArities.length
  tables_wf : ∀ i : Fin sig.inputArities.length,
    (inputTables.getD i.val []).length = univSize ^ (sig.inputArities[i])

private def checkTablesWf (sig : MaxSNPSig) (n : Nat) (ts : List (List Bool)) : Bool :=
  ts.length == sig.inputArities.length &&
    (List.finRange sig.inputArities.length).all fun i => (ts.getD i.val []).length == n ^ (sig.inputArities[i])

private theorem checkTablesWf_iff (sig : MaxSNPSig) (n : Nat) (ts : List (List Bool)) :
    checkTablesWf sig n ts = true ↔
      ts.length = sig.inputArities.length ∧
      ∀ i : Fin sig.inputArities.length, (ts.getD i.val []).length = n ^ (sig.inputArities[i]) := by
  simp [checkTablesWf, Bool.and_eq_true, List.mem_finRange]

/-- Polynomial-size-respecting `ValCodec` for `RelStruct sig` (storing `univSize` in unary so
`univSize < size` holds directly). -/
def relStructCodec (sig : MaxSNPSig) : ValCodec (RelStruct sig) where
  encode G := .pair (codecUnaryNat.encode G.univSize) ((codecList (codecList codecBool)).encode G.inputTables)
  decode
    | .pair u ts => match codecUnaryNat.decode u, (codecList (codecList codecBool)).decode ts with
        | some n, some tables => if hwf : checkTablesWf sig n tables = true then
            some ⟨n, tables, ((checkTablesWf_iff sig n tables).mp hwf).1,
              ((checkTablesWf_iff sig n tables).mp hwf).2⟩ else none
        | _, _ => none
    | _ => none
  encode_decode G := by
    simp only [codecUnaryNat.encode_decode, (codecList (codecList codecBool)).encode_decode]
    simp [(checkTablesWf_iff sig G.univSize G.inputTables).mpr ⟨G.tables_len, G.tables_wf⟩]

/-- Every `RelStruct` encoding strictly bounds `univSize`. -/
theorem relStructCodec_univSize_lt {sig : MaxSNPSig} (G : RelStruct sig) :
    G.univSize < ((relStructCodec sig).encode G).size := by
  have h1 := codecUnaryNat_size G.univSize; simp only [relStructCodec, Val.size]; omega

/-- Quantifier-free first-order formulas over signature `sig`. -/
inductive QFForm (sig : MaxSNPSig) : Type where
  | const (b : Bool) : QFForm sig
  | inAtom (i : Nat) (vars : List (Fin sig.foArity)) : QFForm sig
  | exAtom (j : Nat) (vars : List (Fin sig.foArity)) : QFForm sig
  | not (φ : QFForm sig) : QFForm sig
  | and (φ ψ : QFForm sig) : QFForm sig
  | or (φ ψ : QFForm sig) : QFForm sig
  deriving DecidableEq, Inhabited

/-- Evaluate a quantifier-free formula `φ` on `(G, S)` at first-order assignment `xs`. -/
def QFForm.eval {sig : MaxSNPSig} (G : RelStruct sig) (S : List Bool) (xs : List Nat) :
    QFForm sig → Bool
  | .const b => b
  | .inAtom i vars =>
      let coords := vars.map fun k => xs.getD k.val 0
      (G.inputTables.getD i []).getD (tupleIndex G.univSize coords) false
  | .exAtom j vars =>
      let coords := vars.map fun k => xs.getD k.val 0
      S.getD (existOffset sig j G.univSize + tupleIndex G.univSize coords) false
  | .not φ => !φ.eval G S xs
  | .and φ ψ => φ.eval G S xs && ψ.eval G S xs
  | .or φ ψ => φ.eval G S xs || ψ.eval G S xs

/-- Number of second-order existential atomic occurrences (`exAtom`) in `φ`. -/
def QFForm.numSAtoms {sig : MaxSNPSig} : QFForm sig → Nat
  | .const _ => 0
  | .inAtom _ _ => 0
  | .exAtom _ _ => 1
  | .not φ => φ.numSAtoms
  | .and φ ψ => φ.numSAtoms + ψ.numSAtoms
  | .or φ ψ => φ.numSAtoms + ψ.numSAtoms

/-- Extract `RelStruct.univSize` in `PolyTime`. -/
def relStructUnivSizePoly (sig : MaxSNPSig) : PolyTime (relStructCodec sig) codecNat RelStruct.univSize :=
  ⟨.comp .listLen .fst, fun G => by simp [PolyProg.eval, relStructCodec, codecUnaryNat, Val.fst, codecNat]⟩

/-- Extract `RelStruct.inputTables` in `PolyTime`. -/
def relStructTablesPoly (sig : MaxSNPSig) :
    PolyTime (relStructCodec sig) (codecList (codecList codecBool)) RelStruct.inputTables :=
  ⟨.snd, fun G => by simp [PolyProg.eval, relStructCodec, Val.snd]⟩

/-- Unrolled `PolyTime` computation of `k`-step integer power `x ^ k` for fixed exponent `k`. -/
def polyTime_natPowConst {α : Type} {ca : ValCodec α} {f : α → Nat}
    (hf : PolyTime ca codecNat f) : (k : Nat) → PolyTime ca codecNat (fun e => (f e) ^ k)
  | 0 => let h := polyTime_const ca codecNat 1; ⟨h.prog, fun e => by simpa [Nat.pow_zero] using h.spec e⟩
  | k + 1 => let h := polyTime_natMul (polyTime_natPowConst hf k) hf
      ⟨h.prog, fun e => by simpa [Nat.pow_succ] using h.spec e⟩

/-- Unrolled `PolyTime` computation of `totalSBits sig (G.univSize)` for fixed `sig`. -/
def polyTime_existOffsetList {α : Type} {ca : ValCodec α} {nFn : α → Nat}
    (hn : PolyTime ca codecNat nFn) : (arities : List Nat) →
    PolyTime ca codecNat (fun e => (arities.map fun a => (nFn e) ^ a).sum)
  | [] => polyTime_const ca codecNat 0
  | a :: as => let h := polyTime_natAdd (polyTime_natPowConst hn a) (polyTime_existOffsetList hn as)
      ⟨h.prog, fun e => by simpa using h.spec e⟩

/-- Unrolled `PolyTime` computation of `tupleIndex n (vars.map fun k => xs.getD k.val 0)`. -/
private def tupleIndexVarsPoly {sig : MaxSNPSig} (vars : List (Fin sig.foArity)) :
    PolyTime (codecProd (relStructCodec sig) (codecList codecNat)) codecNat
      (fun q => tupleIndex q.1.univSize (vars.map fun k => q.2.getD k.val 0)) :=
  match vars with
  | [] => polyTime_const _ codecNat 0
  | k :: rest =>
      let h := polyTime_natAdd
        (polyTime_listGetD (0 : Nat) (polyTime_snd (polyTime_id _)) (polyTime_const _ codecNat k.val))
        (polyTime_natMul (polyTime_comp (relStructUnivSizePoly sig) (polyTime_fst (polyTime_id _)))
          (tupleIndexVarsPoly rest))
      ⟨h.prog, fun q => by simpa [tupleIndex] using h.spec q⟩

/-- Unrolled `PolyTime` evaluation of a quantifier-free formula `φ` on `(G, S, xs)`. -/
def qfformEvalPoly (sig : MaxSNPSig) (φ : QFForm sig) :
    PolyTime (codecProd (codecProd (relStructCodec sig) (codecList codecBool)) (codecList codecNat))
      codecBool (fun q => φ.eval q.1.1 q.1.2 q.2) :=
  match φ with
  | .const b => polyTime_const _ codecBool b
  | .inAtom i vars =>
      let hG := polyTime_fst (polyTime_fst (polyTime_id _))
      let h := polyTime_listGetD false
        (polyTime_listGetD ([] : List Bool) (polyTime_comp (relStructTablesPoly sig) hG) (polyTime_const _ codecNat i))
        (polyTime_comp (tupleIndexVarsPoly vars) (polyTime_pair hG (polyTime_snd (polyTime_id _))))
      ⟨h.prog, fun q => by simpa [QFForm.eval] using h.spec q⟩
  | .exAtom j vars =>
      let hG := polyTime_fst (polyTime_fst (polyTime_id _))
      let hoff := polyTime_existOffsetList (polyTime_comp (relStructUnivSizePoly sig) hG) (sig.existArities.take j)
      let hidx := polyTime_comp (tupleIndexVarsPoly vars) (polyTime_pair hG (polyTime_snd (polyTime_id _)))
      let h := polyTime_listGetD false (polyTime_snd (polyTime_fst (polyTime_id _))) (polyTime_natAdd hoff hidx)
      ⟨h.prog, fun q => by simpa [QFForm.eval, existOffset] using h.spec q⟩
  | .not ψ => polyTime_boolNot (qfformEvalPoly sig ψ)
  | .and ψ₁ ψ₂ => polyTime_boolAnd (qfformEvalPoly sig ψ₁) (qfformEvalPoly sig ψ₂)
  | .or ψ₁ ψ₂ => polyTime_boolOr (qfformEvalPoly sig ψ₁) (qfformEvalPoly sig ψ₂)

/-- Unrolled `PolyTime` decoding `tupleOfIndex n r t` for fixed `r`. -/
def tupleOfIndexPoly {α : Type} {ca : ValCodec α} {nFn tFn : α → Nat}
    (hn : PolyTime ca codecNat nFn) (ht : PolyTime ca codecNat tFn) :
    (r : Nat) → PolyTime ca (codecList codecNat) (fun e => tupleOfIndex (nFn e) r (tFn e))
  | 0 => polyTime_const ca (codecList codecNat) []
  | r + 1 => let h := polyTime_listCons (polyTime_natMod ht hn) (tupleOfIndexPoly hn (polyTime_natDiv ht hn) r)
      ⟨h.prog, fun e => by simpa [tupleOfIndex] using h.spec e⟩

/-- Constructive `MAX SNP₀` count `|{x̄ ∈ (Fin G.univSize)^foArity : φ(G, S, x̄)}|`. -/
def maxSNP0Val (sig : MaxSNPSig) (φ : QFForm sig) (G : RelStruct sig) (S : List Bool) : Nat :=
  (List.range (G.univSize ^ sig.foArity)).countP
    fun t => φ.eval G S (tupleOfIndex G.univSize sig.foArity t)

/-- `MAX SNP₀` optimization problem `maxSNP0Problem sig φ`: maximize the number of first-order
tuples `x̄` satisfying quantifier-free formula `φ(x̄, G, S)` over all second-order relations `S`. -/
def maxSNP0Problem (sig : MaxSNPSig) (φ : QFForm sig) : MaxOptProblem where
  Inst := RelStruct sig; Sol := List Bool
  instCodec := relStructCodec sig; solCodec := codecList codecBool
  valid G S := decide (S.length = totalSBits sig G.univSize); val := maxSNP0Val sig φ
  witnesses G := allBoolLists (totalSBits sig G.univSize); witnesses_nonempty G := allBoolLists_nonempty _
  witnesses_complete G S hS := by simp only [decide_eq_true_eq] at hS; exact mem_allBoolLists_iff.mpr hS
  witnesses_sound G S hS := by simp only [decide_eq_true_eq]; exact mem_allBoolLists_iff.mp hS
  valid_poly :=
    let h := polyTime_eq (polyTime_listLen (polyTime_snd (polyTime_id _)))
      (polyTime_existOffsetList (polyTime_comp (relStructUnivSizePoly sig) (polyTime_fst (polyTime_id _)))
        sig.existArities)
    ⟨h.prog, fun p => by rw [h.spec p]; congr 1⟩
  val_poly :=
    let hn := polyTime_comp (relStructUnivSizePoly sig)
      (polyTime_fst (polyTime_id (codecProd (relStructCodec sig) (codecList codecBool))))
    let hrange := polyTime_rangeBounded 1 sig.foArity (polyTime_natPowConst hn sig.foArity) fun p => by
      have hlt := relStructCodec_univSize_lt p.1
      have hp : p.1.univSize ≤ ((codecProd (relStructCodec sig) (codecList codecBool)).encode p).size := by
        simp only [codecProd, Val.size]; omega
      calc p.1.univSize ^ sig.foArity
          ≤ (((codecProd (relStructCodec sig) (codecList codecBool)).encode p).size + 1) ^ sig.foArity :=
            Nat.pow_le_pow_left (by omega) _
        _ = 1 * (((codecProd (relStructCodec sig) (codecList codecBool)).encode p).size + 1) ^ sig.foArity :=
            (Nat.one_mul _).symm
    let hcnt := polyTime_listCountP hrange (polyTime_comp (qfformEvalPoly sig φ)
      (polyTime_pair (polyTime_fst (polyTime_id _))
        (tupleOfIndexPoly (polyTime_comp hn (polyTime_fst (polyTime_id _))) (polyTime_snd (polyTime_id _))
          sig.foArity)))
    ⟨hcnt.prog, fun p => by simpa [maxSNP0Val] using hcnt.spec p⟩

/-- Membership in `MAX SNP`: `InMaxSNP A` witnesses an `L`-reduction from `A` to a `MAX SNP₀`
problem `maxSNP0Problem sig φ`. -/
structure InMaxSNP (A : MaxOptProblem) : Type where
  sig : MaxSNPSig
  φ : QFForm sig
  α : Rat
  β : Rat
  lred : LReduction A (maxSNP0Problem sig φ) α β

/-- Every `MAX SNP₀` problem belongs trivially to `MAX SNP`. -/
def maxSNP0_in_maxSNP (sig : MaxSNPSig) (φ : QFForm sig) : InMaxSNP (maxSNP0Problem sig φ) :=
  ⟨sig, φ, 1, 1, lReduction_refl _⟩

/-- `InMaxSNP` is downward closed under `L`-reductions. -/
def lReduction_inMaxSNP {A B : MaxOptProblem} {α β : Rat}
    (h : LReduction A B α β) (hB : InMaxSNP B) : InMaxSNP A :=
  ⟨hB.sig, hB.φ, α * hB.α, β * hB.β, lReduction_trans h hB.lred⟩

/-! ## Section 4: Canonical Optimization Problems and `MAX SNP₀` Encodings -/

/-- `ValCodec` for any decidably-restricted subtype `{ x : α // pred x = true }`. -/
def codecSubtype {α : Type} (ca : ValCodec α) (pred : α → Bool) :
    ValCodec { x : α // pred x = true } where
  encode s := ca.encode s.val
  decode v := match ca.decode v with
    | some x => if hx : pred x = true then some ⟨x, hx⟩ else none | none => none
  encode_decode s := by simp [ca.encode_decode, s.property]

/-- Forgetful inclusion `{ x : α // pred x = true } → α` in `PolyTime`. -/
def polyTime_subtypeVal {α : Type} (ca : ValCodec α) (pred : α → Bool) :
    PolyTime (codecSubtype ca pred) ca Subtype.val := ⟨.id, fun _ => rfl⟩

/-- Propositional literal `(var, neg)` where `neg = true` denotes `¬x_var`. -/
structure Lit : Type where
  var : Nat
  neg : Bool
  deriving DecidableEq, Inhabited

/-- Evaluate a literal under truth assignment `a : List Bool`. -/
def Lit.eval (a : List Bool) (l : Lit) : Bool := let v := a.getD l.var false; if l.neg then !v else v

/-- `ValCodec` for `Lit`. -/
def codecLit : ValCodec Lit where
  encode l := .pair (.nat l.var) (.bool l.neg)
  decode | .pair (.nat v) (.bool b) => some ⟨v, b⟩ | _ => none
  encode_decode l := by cases l; rfl

/-- Extract `Lit.var` in `PolyTime`. -/
def litVarPoly : PolyTime codecLit codecNat Lit.var :=
  ⟨.fst, fun l => by simp [PolyProg.eval, codecLit, Val.fst, codecNat]⟩

/-- Extract `Lit.neg` in `PolyTime`. -/
def litNegPoly : PolyTime codecLit codecBool Lit.neg :=
  ⟨.snd, fun l => by simp [PolyProg.eval, codecLit, Val.snd, codecBool]⟩

/-- Evaluate `Lit.eval` in `PolyTime`. -/
def polyTime_litEval {γ : Type} {cg : ValCodec γ}
    {ha : γ → List Bool} {hl : γ → Lit}
    (pa : PolyTime cg (codecList codecBool) ha) (pl : PolyTime cg codecLit hl) :
    PolyTime cg codecBool (fun e => (hl e).eval (ha e)) :=
  let hv := polyTime_listGetD false pa (polyTime_comp litVarPoly pl)
  let hneg := polyTime_comp litNegPoly pl
  let h := polyTime_ite hneg (polyTime_boolNot hv) hv
  ⟨h.prog, fun e => by simpa [Lit.eval] using h.spec e⟩

/-- Clause of 1, 2, or 3 literals (`Clause3`). -/
inductive Clause3 : Type where
  | c1 (l1 : Lit) : Clause3
  | c2 (l1 l2 : Lit) : Clause3
  | c3 (l1 l2 l3 : Lit) : Clause3
  deriving DecidableEq, Inhabited

/-- List of literals occurring in a `Clause3`. -/
def Clause3.lits : Clause3 → List Lit
  | .c1 l1 => [l1] | .c2 l1 l2 => [l1, l2] | .c3 l1 l2 l3 => [l1, l2, l3]

/-- Pad a `Clause3` to a 3-tuple of literals preserving truth value identically. -/
def Clause3.toTriple : Clause3 → Lit × Lit × Lit
  | .c1 l1 => (l1, l1, l1) | .c2 l1 l2 => (l1, l2, l2) | .c3 l1 l2 l3 => (l1, l2, l3)

/-- Disjunctive satisfiability evaluation of a `Clause3`. -/
def Clause3.eval (a : List Bool) (cl : Clause3) : Bool :=
  let t := cl.toTriple; t.1.eval a || t.2.1.eval a || t.2.2.eval a

/-- Not-All-Equal (`NAE`) evaluation of a `Clause3`: at least one true and one false literal. -/
def Clause3.evalNAE (a : List Bool) (cl : Clause3) : Bool :=
  let t := cl.toTriple; let b1 := t.1.eval a; let b2 := t.2.1.eval a; let b3 := t.2.2.eval a
  (b1 || b2 || b3) && (!b1 || !b2 || !b3)

/-- Number of literal occurrences of variable `v` in clause `cl`. -/
def Clause3.occCount (v : Nat) (cl : Clause3) : Nat := cl.lits.countP fun l => decide (l.var = v)

/-- Check whether `cl` has exactly 3 literals on pairwise distinct variables. -/
def Clause3.distinctVars : Clause3 → Bool
  | .c3 l1 l2 l3 => decide (l1.var ≠ l2.var) && decide (l1.var ≠ l3.var) && decide (l2.var ≠ l3.var)
  | _ => false

/-- `ValCodec` for `Clause3` (as the 1-, 2-, or 3-element `List Lit`). -/
def codecClause3 : ValCodec Clause3 where
  encode cl := (codecList codecLit).encode cl.lits
  decode v := match (codecList codecLit).decode v with
    | some [l1] => some (.c1 l1) | some [l1, l2] => some (.c2 l1 l2)
    | some [l1, l2, l3] => some (.c3 l1 l2 l3) | _ => none
  encode_decode cl := by cases cl <;> simp [Clause3.lits, (codecList codecLit).encode_decode]

/-- Extract `Clause3.lits` in `PolyTime`. -/
def clause3LitsPoly : PolyTime codecClause3 (codecList codecLit) Clause3.lits := ⟨.id, fun _ => rfl⟩

/-- Extract the padded literal triple `(l1, l2, l3)` from a `Clause3` in `PolyTime`. -/
def clause3TriplePoly : PolyTime codecClause3 (codecProd codecLit (codecProd codecLit codecLit)) Clause3.toTriple :=
  let d : Lit := ⟨0, false⟩; let hlen := polyTime_listLen clause3LitsPoly
  let hl1 := polyTime_listGetD d clause3LitsPoly (polyTime_const _ codecNat 0)
  let hl2 := polyTime_ite (polyTime_eq hlen (polyTime_const _ codecNat 1)) hl1
    (polyTime_listGetD d clause3LitsPoly (polyTime_const _ codecNat 1))
  let hl3 := polyTime_ite (polyTime_eq hlen (polyTime_const _ codecNat 3))
    (polyTime_listGetD d clause3LitsPoly (polyTime_const _ codecNat 2)) hl2
  let h := polyTime_pair hl1 (polyTime_pair hl2 hl3)
  ⟨h.prog, fun cl => by have hs := h.spec cl; cases cl <;> simpa [Clause3.lits, Clause3.toTriple] using hs⟩

/-- Total literal occurrences of variable `v` across all clauses. -/
def varOccCount (clauses : List Clause3) (v : Nat) : Nat := (clauses.map (Clause3.occCount v)).sum

/-- Boolean well-formedness test for `CNF3Inst`: all variable indices strictly below `numVars`. -/
def cnf3WfCheck (numVars : Nat) (clauses : List Clause3) : Bool :=
  clauses.all fun cl => cl.lits.all fun l => decide (l.var < numVars)

/-- `ValCodec` pairing a unary natural size bound with a well-formed list. -/
def codecUnaryNatList {α β : Type} (ca : ValCodec α) (wf : Nat → List α → Bool)
    (nv : β → Nat) (xs : β → List α) (mk : ∀ n l, wf n l = true → β)
    (hwf : ∀ b, wf (nv b) (xs b) = true) (eta : ∀ b h, mk (nv b) (xs b) h = b) : ValCodec β where
  encode b := .pair (codecUnaryNat.encode (nv b)) ((codecList ca).encode (xs b))
  decode
    | .pair u cs => match codecUnaryNat.decode u, (codecList ca).decode cs with
        | some n, some l => if h : wf n l = true then some (mk n l h) else none | _, _ => none
    | _ => none
  encode_decode b := by simp only [codecUnaryNat.encode_decode, (codecList ca).encode_decode, hwf b, ↓reduceDIte, eta]

/-- `MAX-3SAT` instance: `numVars` variables and a list of clauses of width `≤ 3`. -/
structure CNF3Inst : Type where
  numVars : Nat
  clauses : List Clause3
  vars_lt : ∀ cl ∈ clauses, ∀ l ∈ cl.lits, l.var < numVars
  deriving DecidableEq

/-- `ValCodec` for `CNF3Inst` storing `numVars` in unary so `numVars < size`. -/
def codecCNF3Inst : ValCodec CNF3Inst :=
  codecUnaryNatList codecClause3 cnf3WfCheck CNF3Inst.numVars CNF3Inst.clauses
    (fun nv cls h => ⟨nv, cls, by simp only [cnf3WfCheck, List.all_eq_true, decide_eq_true_eq] at h; exact h⟩)
    (fun x => by simp only [cnf3WfCheck, List.all_eq_true, decide_eq_true_eq]; exact x.vars_lt)
    (fun ⟨_, _, _⟩ _ => rfl)

/-- Size bounds on `CNF3Inst` encoding: both `numVars` and `clauses.length` are `< size`. -/
theorem cnf3Inst_size_bounds (x : CNF3Inst) :
    x.numVars < (codecCNF3Inst.encode x).size ∧ x.clauses.length < (codecCNF3Inst.encode x).size := by
  have h1 := codecUnaryNat_size x.numVars; have h2 := codecList_length_lt_size codecClause3 x.clauses
  simp only [codecCNF3Inst, codecUnaryNatList, Val.size]; omega

/-- Extract `CNF3Inst.numVars` in `PolyTime`. -/
def cnf3NumVarsPoly : PolyTime codecCNF3Inst codecNat CNF3Inst.numVars :=
  ⟨.comp .listLen .fst, fun x => by
    simp [PolyProg.eval, codecCNF3Inst, codecUnaryNatList, codecUnaryNat, Val.fst, codecNat]⟩

/-- Extract `CNF3Inst.clauses` in `PolyTime`. -/
def cnf3ClausesPoly : PolyTime codecCNF3Inst (codecList codecClause3) CNF3Inst.clauses :=
  ⟨.snd, fun x => by simp [PolyProg.eval, codecCNF3Inst, codecUnaryNatList, Val.snd]⟩

/-- `MAX-E3SAT` instance: every clause has exactly 3 literals on pairwise distinct variables. -/
abbrev E3CNFInst : Type := { x : CNF3Inst // x.clauses.all Clause3.distinctVars = true }

/-- `ValCodec` for `E3CNFInst`. -/
def codecE3CNFInst : ValCodec E3CNFInst := codecSubtype codecCNF3Inst fun x => x.clauses.all Clause3.distinctVars

/-- Bounded-occurrence `MAX-3SAT(B)` instance: every variable occurs at most `B` times. -/
abbrev CNF3BInst (B : Nat) : Type :=
  { x : CNF3Inst // (List.range x.numVars).all (fun v => decide (varOccCount x.clauses v ≤ B)) = true }

/-- `ValCodec` for `CNF3BInst B`. -/
def codecCNF3BInst (B : Nat) : ValCodec (CNF3BInst B) :=
  codecSubtype codecCNF3Inst fun x => (List.range x.numVars).all fun v => decide (varOccCount x.clauses v ≤ B)

/-- Disjunctive 2-literal clause `l1 ∨ l2` for `MAX-2SAT`. -/
structure Clause2 : Type where
  l1 : Lit
  l2 : Lit
  deriving DecidableEq, Inhabited

/-- Evaluate a `Clause2` under assignment `a`. -/
def Clause2.eval (a : List Bool) (cl : Clause2) : Bool := cl.l1.eval a || cl.l2.eval a

/-- `ValCodec` for `Clause2`. -/
def codecClause2 : ValCodec Clause2 where
  encode cl := .pair (codecLit.encode cl.l1) (codecLit.encode cl.l2)
  decode
    | .pair a b => match codecLit.decode a, codecLit.decode b with
        | some l1, some l2 => some ⟨l1, l2⟩ | _, _ => none
    | _ => none
  encode_decode cl := by cases cl; simp [codecLit.encode_decode]

/-- `MAX-2SAT` instance: `numVars` variables and a list of 2-literal clauses. -/
structure CNF2Inst : Type where
  numVars : Nat
  clauses : List Clause2
  vars_lt : ∀ cl ∈ clauses, cl.l1.var < numVars ∧ cl.l2.var < numVars
  deriving DecidableEq

private def cnf2WfCheck (nv : Nat) (cs : List Clause2) : Bool :=
  cs.all fun cl => decide (cl.l1.var < nv) && decide (cl.l2.var < nv)

/-- `ValCodec` for `CNF2Inst` storing `numVars` in unary. -/
def codecCNF2Inst : ValCodec CNF2Inst :=
  codecUnaryNatList codecClause2 cnf2WfCheck CNF2Inst.numVars CNF2Inst.clauses
    (fun nv cls h => ⟨nv, cls, by
      simp only [cnf2WfCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h⟩)
    (fun x => by
      simp only [cnf2WfCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact x.vars_lt)
    (fun ⟨_, _, _⟩ _ => rfl)

/-- Undirected multigraph instance with ordered edge pairs `(u, v)` (`u < v < numVerts`). -/
structure MultiGraphInst : Type where
  numVerts : Nat
  edges : List (Nat × Nat)
  edges_wf : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < numVerts
  deriving DecidableEq

private def multiGraphWfCheck (nv : Nat) (es : List (Nat × Nat)) : Bool :=
  es.all fun e => decide (e.1 < e.2) && decide (e.2 < nv)

/-- `ValCodec` for `MultiGraphInst` storing `numVerts` in unary. -/
def codecMultiGraphInst : ValCodec MultiGraphInst :=
  codecUnaryNatList (codecProd codecNat codecNat) multiGraphWfCheck MultiGraphInst.numVerts
    MultiGraphInst.edges
    (fun nv es h => ⟨nv, es, by
      simp only [multiGraphWfCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h⟩)
    (fun G => by
      simp only [multiGraphWfCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact G.edges_wf)
    (fun ⟨_, _, _⟩ _ => rfl)

/-- Simple undirected graph (`edges.Nodup`). -/
abbrev GraphInst : Type := { G : MultiGraphInst // decide G.edges.Nodup = true }

/-- `ValCodec` for `GraphInst`. -/
def codecGraphInst : ValCodec GraphInst := codecSubtype codecMultiGraphInst fun G => decide G.edges.Nodup

/-- Incident degree of vertex `v` in edge list `edges`. -/
def graphDeg (edges : List (Nat × Nat)) (v : Nat) : Nat :=
  (edges.filter fun e => decide (e.1 = v) || decide (e.2 = v)).length

/-- Neighbor list of vertex `v` induced by edge list `edges`. -/
def graphNbrs (edges : List (Nat × Nat)) (v : Nat) : List Nat :=
  edges.filterMap fun e => if e.1 = v then some e.2 else if e.2 = v then some e.1 else none

/-- Bounded-degree simple graph for `MAX-IS-B`: every vertex has degree `≤ B`. -/
abbrev BoundedDegGraphInst (B : Nat) : Type :=
  { G : GraphInst // (List.range G.val.numVerts).all (fun v => decide (graphDeg G.val.edges v ≤ B)) = true }

/-- `ValCodec` for `BoundedDegGraphInst B`. -/
def codecBoundedDegGraphInst (B : Nat) : ValCodec (BoundedDegGraphInst B) :=
  codecSubtype codecGraphInst fun G =>
    (List.range G.val.numVerts).all fun v => decide (graphDeg G.val.edges v ≤ B)

/-- Shared `PolyTime` clause-counting objective for `CNF3Inst` formulas parameterized by a
Boolean combiner `comb b1 b2 b3`. -/
def cnf3EvalCountPoly (comb : Bool → Bool → Bool → Bool)
    (hcomb : PolyTime (codecProd codecBool (codecProd codecBool codecBool)) codecBool
      (fun p => comb p.1 p.2.1 p.2.2)) :
    PolyTime (codecProd codecCNF3Inst (codecList codecBool)) codecNat
      (fun p => p.1.clauses.countP fun cl =>
        let t := cl.toTriple; comb (t.1.eval p.2) (t.2.1.eval p.2) (t.2.2.eval p.2)) :=
  let hcls := polyTime_comp cnf3ClausesPoly (polyTime_fst (polyTime_id _))
  let htri := polyTime_comp clause3TriplePoly (polyTime_snd (polyTime_id _))
  let ha := polyTime_comp (polyTime_snd (polyTime_id _)) (polyTime_fst (polyTime_id _))
  polyTime_listCountP hcls (polyTime_comp hcomb (polyTime_pair (polyTime_litEval ha (polyTime_fst htri))
    (polyTime_pair (polyTime_litEval ha (polyTime_fst (polyTime_snd htri)))
      (polyTime_litEval ha (polyTime_snd (polyTime_snd htri))))))

private def validLenPoly {α : Type} (ca : ValCodec α) (nFn : α → Nat)
    (hn : PolyTime ca codecNat nFn) :
    PolyTime (codecProd ca (codecList codecBool)) codecBool (fun p => decide (p.2.length = nFn p.1)) :=
  let h := polyTime_eq (polyTime_listLen (polyTime_snd (polyTime_id _)))
    (polyTime_comp hn (polyTime_fst (polyTime_id _)))
  ⟨h.prog, fun p => by rw [h.spec p]; congr 1⟩

/-- Canonical `MAX-3SAT` combinatorial maximization problem. -/
def max3SAT : MaxOptProblem where
  Inst := CNF3Inst; Sol := List Bool; instCodec := codecCNF3Inst; solCodec := codecList codecBool
  valid x a := decide (a.length = x.numVars); val x a := x.clauses.countP (Clause3.eval a)
  witnesses x := allBoolLists x.numVars; witnesses_nonempty x := allBoolLists_nonempty _
  witnesses_complete x a ha := mem_allBoolLists_iff.mpr (by simpa using ha)
  witnesses_sound x a ha := by simpa using mem_allBoolLists_iff.mp ha
  valid_poly := validLenPoly codecCNF3Inst CNF3Inst.numVars cnf3NumVarsPoly
  val_poly :=
    let c3 := codecProd codecBool (codecProd codecBool codecBool)
    let h := cnf3EvalCountPoly (fun b1 b2 b3 => b1 || b2 || b3)
      (polyTime_boolOr (polyTime_boolOr (polyTime_fst (polyTime_id c3))
        (polyTime_fst (polyTime_snd (polyTime_id c3)))) (polyTime_snd (polyTime_snd (polyTime_id c3))))
    ⟨h.prog, fun p => h.spec p⟩

/-- Canonical `MAX-NAE-3SAT` combinatorial maximization problem. -/
def maxNAE3SAT : MaxOptProblem where
  Inst := CNF3Inst; Sol := List Bool; instCodec := codecCNF3Inst; solCodec := codecList codecBool
  valid x a := decide (a.length = x.numVars); val x a := x.clauses.countP (Clause3.evalNAE a)
  witnesses := max3SAT.witnesses; witnesses_nonempty := max3SAT.witnesses_nonempty
  witnesses_complete := max3SAT.witnesses_complete; witnesses_sound := max3SAT.witnesses_sound
  valid_poly := max3SAT.valid_poly
  val_poly :=
    let c3 := codecProd codecBool (codecProd codecBool codecBool)
    let b1 := polyTime_fst (polyTime_id c3); let b2 := polyTime_fst (polyTime_snd (polyTime_id c3))
    let b3 := polyTime_snd (polyTime_snd (polyTime_id c3))
    let h := cnf3EvalCountPoly (fun b1 b2 b3 => (b1 || b2 || b3) && (!b1 || !b2 || !b3))
      (polyTime_boolAnd (polyTime_boolOr (polyTime_boolOr b1 b2) b3)
        (polyTime_boolOr (polyTime_boolOr (polyTime_boolNot b1) (polyTime_boolNot b2)) (polyTime_boolNot b3)))
    ⟨h.prog, fun p => h.spec p⟩

/-- Restrict a maximization problem `A` to instances satisfying `pred : A.Inst → Bool`. -/
def restrictProblem (A : MaxOptProblem) (pred : A.Inst → Bool) : MaxOptProblem where
  Inst := { x : A.Inst // pred x = true }; Sol := A.Sol
  instCodec := codecSubtype A.instCodec pred; solCodec := A.solCodec
  valid x y := A.valid x.val y; val x y := A.val x.val y
  witnesses x := A.witnesses x.val; witnesses_nonempty x := A.witnesses_nonempty x.val
  witnesses_complete x := A.witnesses_complete x.val; witnesses_sound x := A.witnesses_sound x.val
  valid_poly := polyTime_comp A.valid_poly
    (polyTime_pair (polyTime_comp (polyTime_subtypeVal A.instCodec pred) (polyTime_fst (polyTime_id _)))
      (polyTime_snd (polyTime_id _)))
  val_poly := polyTime_comp A.val_poly
    (polyTime_pair (polyTime_comp (polyTime_subtypeVal A.instCodec pred) (polyTime_fst (polyTime_id _)))
      (polyTime_snd (polyTime_id _)))

/-- Exact `(1, 1)` `L`-reduction from a restricted subproblem into its ambient problem. -/
def restrictProblem_lReduction (A : MaxOptProblem) (pred : A.Inst → Bool) :
    LReduction (restrictProblem A pred) A 1 1 where
  alpha_pos := one_pos; beta_pos := one_pos; f := Subtype.val
  f_poly := polyTime_subtypeVal A.instCodec pred; g _ y := y; g_poly := polyTime_snd (polyTime_id _)
  g_valid _ _ hy := hy
  opt_bound _ := by simp [MaxOptProblem.optVal, restrictProblem]
  gap_bound _ _ _ := by simp [MaxOptProblem.optVal, restrictProblem]

/-- Canonical `MAX-E3SAT` maximization problem (exact 3 distinct variables per clause). -/
def maxE3SAT : MaxOptProblem :=
  restrictProblem max3SAT fun x => x.clauses.all Clause3.distinctVars

/-- Bounded-occurrence `MAX-3SAT(B)` maximization problem. -/
def max3SATB (B : Nat) : MaxOptProblem :=
  restrictProblem max3SAT fun x =>
    (List.range x.numVars).all fun v => decide (varOccCount x.clauses v ≤ B)

/-- Extract `CNF2Inst.numVars` in `PolyTime`. -/
def cnf2NumVarsPoly : PolyTime codecCNF2Inst codecNat CNF2Inst.numVars where
  prog := .comp .listLen .fst
  spec x := by simp [PolyProg.eval, codecCNF2Inst, codecUnaryNatList, codecUnaryNat, Val.fst, codecNat]

/-- Extract `CNF2Inst.clauses` in `PolyTime`. -/
def cnf2ClausesPoly : PolyTime codecCNF2Inst (codecList codecClause2) CNF2Inst.clauses where
  prog := .snd
  spec x := by simp [PolyProg.eval, codecCNF2Inst, codecUnaryNatList, Val.snd]

/-- Size bounds on `CNF2Inst` encoding: both `numVars` and `clauses.length` are `< size`. -/
theorem cnf2Inst_size_bounds (x : CNF2Inst) :
    x.numVars < (codecCNF2Inst.encode x).size ∧ x.clauses.length < (codecCNF2Inst.encode x).size := by
  have h1 := codecUnaryNat_size x.numVars
  have h2 := codecList_length_lt_size codecClause2 x.clauses
  simp only [codecCNF2Inst, codecUnaryNatList, Val.size]; omega

/-- Extract `MultiGraphInst.numVerts` in `PolyTime`. -/
def multiGraphNumVertsPoly : PolyTime codecMultiGraphInst codecNat MultiGraphInst.numVerts where
  prog := .comp .listLen .fst
  spec G := by simp [PolyProg.eval, codecMultiGraphInst, codecUnaryNatList, codecUnaryNat, Val.fst, codecNat]

/-- Extract `MultiGraphInst.edges` in `PolyTime`. -/
def multiGraphEdgesPoly :
    PolyTime codecMultiGraphInst (codecList (codecProd codecNat codecNat)) MultiGraphInst.edges where
  prog := .snd
  spec G := by simp [PolyProg.eval, codecMultiGraphInst, codecUnaryNatList, Val.snd]

/-- Size bounds on `MultiGraphInst` encoding: both `numVerts` and `edges.length` are `< size`. -/
theorem multiGraphInst_size_bounds (G : MultiGraphInst) :
    G.numVerts < (codecMultiGraphInst.encode G).size ∧ G.edges.length < (codecMultiGraphInst.encode G).size := by
  have h1 := codecUnaryNat_size G.numVerts
  have h2 := codecList_length_lt_size (codecProd codecNat codecNat) G.edges
  simp only [codecMultiGraphInst, codecUnaryNatList, Val.size]; omega

/-- Canonical `MAX-2SAT` combinatorial maximization problem. -/
def max2SAT : MaxOptProblem where
  Inst := CNF2Inst; Sol := List Bool; instCodec := codecCNF2Inst; solCodec := codecList codecBool
  valid x a := decide (a.length = x.numVars); val x a := x.clauses.countP (Clause2.eval a)
  witnesses x := allBoolLists x.numVars; witnesses_nonempty x := allBoolLists_nonempty _
  witnesses_complete x a ha := mem_allBoolLists_iff.mpr (by simpa using ha)
  witnesses_sound x a ha := by simpa using mem_allBoolLists_iff.mp ha
  valid_poly := validLenPoly codecCNF2Inst CNF2Inst.numVars cnf2NumVarsPoly
  val_poly :=
    let hl1 : PolyTime codecClause2 codecLit Clause2.l1 :=
      ⟨.fst, fun cl => by simp [PolyProg.eval, codecClause2, Val.fst]⟩
    let hl2 : PolyTime codecClause2 codecLit Clause2.l2 :=
      ⟨.snd, fun cl => by simp [PolyProg.eval, codecClause2, Val.snd]⟩
    let hcls := polyTime_comp cnf2ClausesPoly (polyTime_fst (polyTime_id _))
    let hassign := polyTime_comp (polyTime_snd (polyTime_id _)) (polyTime_fst (polyTime_id _))
    let h := polyTime_listCountP hcls (polyTime_boolOr
      (polyTime_litEval hassign (polyTime_comp hl1 (polyTime_snd (polyTime_id _))))
      (polyTime_litEval hassign (polyTime_comp hl2 (polyTime_snd (polyTime_id _)))))
    ⟨h.prog, fun p => h.spec p⟩

/-- `MAX-CUT` on undirected multigraphs. -/
def maxCutMulti : MaxOptProblem where
  Inst := MultiGraphInst; Sol := List Bool; instCodec := codecMultiGraphInst; solCodec := codecList codecBool
  valid G S := decide (S.length = G.numVerts)
  val G S := G.edges.countP fun e => S.getD e.1 false != S.getD e.2 false
  witnesses G := allBoolLists G.numVerts; witnesses_nonempty G := allBoolLists_nonempty _
  witnesses_complete G S hS := mem_allBoolLists_iff.mpr (by simpa using hS)
  witnesses_sound G S hS := by simpa using mem_allBoolLists_iff.mp hS
  valid_poly := validLenPoly codecMultiGraphInst MultiGraphInst.numVerts multiGraphNumVertsPoly
  val_poly :=
    let cEnv := codecProd codecMultiGraphInst (codecList codecBool)
    let hS := polyTime_comp (polyTime_snd (polyTime_id cEnv))
      (polyTime_fst (polyTime_id (codecProd cEnv (codecProd codecNat codecNat))))
    let he := polyTime_snd (polyTime_id (codecProd cEnv (codecProd codecNat codecNat)))
    let h := polyTime_listCountP (p := fun q (e : Nat × Nat) =>
        xor (q.2.getD e.1 false) (q.2.getD e.2 false))
      (polyTime_comp multiGraphEdgesPoly (polyTime_fst (polyTime_id cEnv)))
      (polyTime_boolXor (polyTime_listGetD false hS (polyTime_fst he))
        (polyTime_listGetD false hS (polyTime_snd he)))
    ⟨h.prog, fun p => by
      have hs := h.spec p
      have heq : (fun e : Nat × Nat => xor (p.2.getD e.1 false) (p.2.getD e.2 false)) =
          (fun e : Nat × Nat => p.2.getD e.1 false != p.2.getD e.2 false) :=
        funext fun e => by cases p.2.getD e.1 false <;> cases p.2.getD e.2 false <;> rfl
      rw [heq] at hs; exact hs⟩

/-- Canonical `MAX-CUT` combinatorial maximization problem on simple graphs. -/
def maxCut : MaxOptProblem := restrictProblem maxCutMulti fun (G : MultiGraphInst) => decide G.edges.Nodup

/-- Boolean independent-set check over edge list `edges` and indicator list `S`. -/
def isIndSetBool (edges : List (Nat × Nat)) (S : List Bool) : Bool :=
  edges.all fun e => !(S.getD e.1 false && S.getD e.2 false)

private theorem isIndSetBool_replicate_false (edges : List (Nat × Nat)) (n : Nat) :
    isIndSetBool edges (List.replicate n false) = true := by
  simp only [isIndSetBool, List.all_eq_true]
  intro e _
  have hget : ∀ k : Nat, (List.replicate n false).getD k false = false := fun k => by
    rw [List.getD_eq_getElem?_getD]; cases hk : (List.replicate n false)[k]? with
    | none => rfl | some b => exact (List.eq_of_mem_replicate (List.mem_of_getElem? hk)) ▸ rfl
  simp only [hget e.1, hget e.2, Bool.and_self, Bool.not_false]

private def isIndSetBoolPoly (B : Nat) :
    PolyTime (codecProd (codecBoundedDegGraphInst B) (codecList codecBool)) codecBool
      (fun p => isIndSetBool p.1.val.val.edges p.2) :=
  let cEnv := codecProd (codecBoundedDegGraphInst B) (codecList codecBool)
  let hmg : PolyTime cEnv codecMultiGraphInst (fun p => p.1.val.val) :=
    polyTime_comp (polyTime_subtypeVal _ _)
      (polyTime_comp (polyTime_subtypeVal _ _) (polyTime_fst (polyTime_id cEnv)))
  let hS := polyTime_comp (polyTime_snd (polyTime_id cEnv))
    (polyTime_fst (polyTime_id (codecProd cEnv (codecProd codecNat codecNat))))
  let he := polyTime_snd (polyTime_id (codecProd cEnv (codecProd codecNat codecNat)))
  let hind_body : PolyTime (codecProd cEnv (codecProd codecNat codecNat)) codecBool
      (fun r => !(r.1.2.getD r.2.1 false && r.1.2.getD r.2.2 false)) :=
    polyTime_boolNot (polyTime_boolAnd
      (polyTime_listGetD false hS (polyTime_fst he))
      (polyTime_listGetD false hS (polyTime_snd he)))
  let hAll := polyTime_listAll
    (p := fun (q : BoundedDegGraphInst B × List Bool) (e : Nat × Nat) =>
      !(q.2.getD e.1 false && q.2.getD e.2 false))
    (polyTime_comp multiGraphEdgesPoly hmg) hind_body
  ⟨hAll.prog, fun p => hAll.spec p⟩

/-- Canonical bounded-degree `MAX-IS-B` combinatorial maximization problem. -/
def maxISB (B : Nat) : MaxOptProblem where
  Inst := BoundedDegGraphInst B; Sol := List Bool
  instCodec := codecBoundedDegGraphInst B; solCodec := codecList codecBool
  valid G S := decide (S.length = G.val.val.numVerts) && isIndSetBool G.val.val.edges S
  val _ S := S.countP (fun b => b)
  witnesses G := (allBoolLists G.val.val.numVerts).filter fun S => isIndSetBool G.val.val.edges S
  witnesses_nonempty G := List.ne_nil_of_mem (List.mem_filter.mpr
    ⟨mem_allBoolLists_iff.mpr List.length_replicate, isIndSetBool_replicate_false _ _⟩)
  witnesses_complete G S hS := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
    exact List.mem_filter.mpr ⟨mem_allBoolLists_iff.mpr hS.1, hS.2⟩
  witnesses_sound G S hS := by
    rcases List.mem_filter.mp hS with ⟨h1, h2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨mem_allBoolLists_iff.mp h1, h2⟩
  valid_poly :=
    let cEnv := codecProd (codecBoundedDegGraphInst B) (codecList codecBool)
    let hmg : PolyTime cEnv codecMultiGraphInst (fun p => p.1.val.val) :=
      polyTime_comp (polyTime_subtypeVal _ _)
        (polyTime_comp (polyTime_subtypeVal _ _) (polyTime_fst (polyTime_id cEnv)))
    let hlen := polyTime_eq (polyTime_listLen (polyTime_snd (polyTime_id cEnv)))
      (polyTime_comp multiGraphNumVertsPoly hmg)
    polyTime_boolAnd hlen (isIndSetBoolPoly B)
  val_poly := polyTime_listCountP (polyTime_snd (polyTime_id _)) (polyTime_snd (polyTime_id _))

/-- Trivial `(1, 1)` `L`-reduction from `MAX-E3SAT` into `MAX-3SAT`. -/
def maxE3SAT_lReduces_to_max3SAT : LReduction maxE3SAT max3SAT 1 1 :=
  restrictProblem_lReduction max3SAT _

/-- Trivial `(1, 1)` `L`-reduction from `MAX-3SAT(B)` into `MAX-3SAT`. -/
def max3SATB_lReduces_to_max3SAT (B : Nat) : LReduction (max3SATB B) max3SAT 1 1 :=
  restrictProblem_lReduction max3SAT _

/-- Trivial `(1, 1)` `L`-reduction from simple-graph `MAX-CUT` into multigraph `MAX-CUT`. -/
def maxCut_lReduces_to_maxCutMulti : LReduction maxCut maxCutMulti 1 1 :=
  restrictProblem_lReduction maxCutMulti _

/-! ### Explicit `MAX SNP₀` Encodings for Canonical Problems -/

/-- Row-major binary relation table of length `n * n`. -/
def makeBinaryTable (n : Nat) (pred : Nat → Nat → Bool) : List Bool :=
  (List.range (n * n)).map fun t => pred (t % n) (t / n)

private theorem makeBinaryTable_length (n : Nat) (pred : Nat → Nat → Bool) :
    (makeBinaryTable n pred).length = n * n := by
  simp [makeBinaryTable]

private theorem makeBinaryTable_getD {n a b : Nat} (pred : Nat → Nat → Bool)
    (ha : a < n) (hb : b < n) :
    (makeBinaryTable n pred).getD (tupleIndex n [a, b]) false = pred a b := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hidx : tupleIndex n [a, b] = a + n * b := by simp [tupleIndex]
  have hlt : a + n * b < n * n := by
    have : n * b + n ≤ n * n := by
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left n (Nat.succ_le_of_lt hb)
    omega
  have hmod : (a + n * b) % n = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdiv : (a + n * b) / n = b := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [hidx, makeBinaryTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hlt]
  simp [hmod, hdiv]

/-- Construct `makeBinaryTable (nFn e) (pred e)` in `PolyTime`. -/
private def polyTime_makeBinaryTable {γ : Type} {cg : ValCodec γ}
    {nFn : γ → Nat} {pred : γ → Nat → Nat → Bool}
    (hn : PolyTime cg codecNat nFn)
    (hle : ∀ e : γ, nFn e ≤ (cg.encode e).size)
    (hp : PolyTime (codecProd cg (codecProd codecNat codecNat)) codecBool
      (fun q => pred q.1 q.2.1 q.2.2)) :
    PolyTime cg (codecList codecBool) (fun e => makeBinaryTable (nFn e) (pred e)) :=
  let hrange := polyTime_rangeBounded 1 2 (polyTime_natMul hn hn) fun e => by
    have h1 := hle e
    calc nFn e * nFn e ≤ ((cg.encode e).size + 1) * ((cg.encode e).size + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 1 * ((cg.encode e).size + 1) ^ 2 := by ring
  let hfst := polyTime_fst (polyTime_id (codecProd cg codecNat))
  let hsnd := polyTime_snd (polyTime_id (codecProd cg codecNat))
  let hn' := polyTime_comp hn hfst
  let hp_pair := polyTime_pair hfst (polyTime_pair (polyTime_natMod hsnd hn') (polyTime_natDiv hsnd hn'))
  let h := polyTime_listMap hrange (polyTime_comp hp hp_pair)
  ⟨h.prog, fun e => by simpa [makeBinaryTable] using h.spec e⟩

private theorem countP_nodup_range_bij {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (N : Nat) (P : Nat → Bool) (Q : α → Bool) (idx : α → Nat) (inv : Nat → α)
    (h_map : ∀ a ∈ xs, idx a < N ∧ inv (idx a) = a ∧ P (idx a) = Q a)
    (h_inv : ∀ t < N, P t = true → inv t ∈ xs ∧ idx (inv t) = t) :
    (List.range N).countP P = xs.countP Q := by
  have to_range : (List.range N).countP P = ((Finset.range N).filter fun i => P i = true).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_range (n := N)).filter _)]
    congr 1; ext x; simp [List.mem_range]
  have to_xs : xs.countP Q = (xs.toFinset.filter fun a => Q a = true).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext a; simp
  rw [to_range, to_xs]
  symm
  refine Finset.card_bij (fun a _ => idx a) ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_range] at ha ⊢
    rcases h_map a ha.1 with ⟨h1, _, h3⟩; exact ⟨h1, h3.trans ha.2⟩
  · intro a₁ ha₁ a₂ ha₂ heq; simp only [Finset.mem_filter, List.mem_toFinset] at ha₁ ha₂
    rw [← (h_map a₁ ha₁.1).2.1, heq, (h_map a₂ ha₂.1).2.1]
  · intro t ht; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at ht ⊢
    rcases h_inv t ht.1 ht.2 with ⟨hm, hback⟩
    have h3 := (h_map (inv t) hm).2.2; rw [hback] at h3
    exact ⟨inv t, ⟨hm, h3.symm.trans ht.2⟩, hback⟩

private theorem countP_range_bij {M N : Nat} {P Q : Nat → Bool} (idx inv : Nat → Nat)
    (h_map : ∀ c < M, idx c < N ∧ inv (idx c) = c ∧ P (idx c) = Q c)
    (h_inv : ∀ t < N, P t = true → inv t < M ∧ idx (inv t) = t) :
    (List.range N).countP P = (List.range M).countP Q :=
  countP_nodup_range_bij (List.nodup_range) N P Q idx inv
    (fun c hc => h_map c (List.mem_range.mp hc))
    (fun t ht hp => let ⟨hm, hb⟩ := h_inv t ht hp; ⟨List.mem_range.mpr hm, hb⟩)

/-- Row-major unary relation table of length `n`. -/
def makeUnaryTable (n : Nat) (pred : Nat → Bool) : List Bool := (List.range n).map pred

private theorem makeUnaryTable_length (n : Nat) (pred : Nat → Bool) :
    (makeUnaryTable n pred).length = n := by simp [makeUnaryTable]

private theorem makeUnaryTable_getD {n a : Nat} (pred : Nat → Bool) (ha : a < n) :
    (makeUnaryTable n pred).getD a false = pred a := by
  rw [makeUnaryTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]; rfl

private def polyTime_makeUnaryTable {γ : Type} {cg : ValCodec γ}
    {nFn : γ → Nat} {pred : γ → Nat → Bool}
    (hn : PolyTime cg codecNat nFn) (hle : ∀ e : γ, nFn e ≤ (cg.encode e).size)
    (hp : PolyTime (codecProd cg codecNat) codecBool (fun q => pred q.1 q.2)) :
    PolyTime cg (codecList codecBool) (fun e => makeUnaryTable (nFn e) (pred e)) :=
  polyTime_listMap (polyTime_rangeBounded 1 1 hn fun e => by have := hle e; simp; omega) hp

private def polyTime_listConstMap {γ α : Type} {cg : ValCodec γ} {ca : ValCodec α}
    (f : Nat → γ → α) (hf : ∀ k, PolyTime cg ca (f k)) :
    (k : Nat) → PolyTime cg (codecList ca) (fun e => (List.range k).map fun i => f i e)
  | 0 => polyTime_const _ _ []
  | k + 1 =>
      let h := polyTime_listAppend (polyTime_listConstMap f hf k)
        (polyTime_listCons (hf k) (polyTime_const _ _ []))
      ⟨h.prog, fun e => by simpa [List.range_succ] using h.spec e⟩

private def lReduction_unit_of_equiv {A B : MaxOptProblem}
    (f : A.Inst → B.Inst) (hf : PolyTime A.instCodec B.instCodec f)
    (g : A.Inst → B.Sol → A.Sol)
    (hg : PolyTime (codecProd A.instCodec B.solCodec) A.solCodec (fun p => g p.1 p.2))
    (embed : A.Inst → A.Sol → B.Sol)
    (h1 : ∀ x y, B.valid (f x) y = true → A.valid x (g x y) = true ∧ B.val (f x) y = A.val x (g x y))
    (h2 : ∀ x z, A.valid x z = true → B.valid (f x) (embed x z) = true ∧ A.val x z = B.val (f x) (embed x z)) :
    LReduction A B 1 1 where
  alpha_pos := one_pos; beta_pos := one_pos; f := f; f_poly := hf; g := g; g_poly := hg
  g_valid x y hy := (h1 x y hy).1
  opt_bound x := by
    rcases B.optVal_attained (f x) with ⟨y, hy, hye⟩; have ⟨hgv, hge⟩ := h1 x y hy
    have hle : B.optVal (f x) ≤ A.optVal x := by rw [← hye, hge]; exact A.val_le_optVal hgv
    simp only [one_mul]; exact Nat.cast_le.mpr hle
  gap_bound x y hy := by
    rcases A.optVal_attained x with ⟨z, hz, hze⟩; have ⟨hev, hee⟩ := h2 x z hz
    have hle1 : A.optVal x ≤ B.optVal (f x) := by rw [← hze, hee]; exact B.val_le_optVal hev
    have ⟨_, hge⟩ := h1 x y hy
    have h1r : (A.optVal x : Rat) ≤ (B.optVal (f x) : Rat) := Nat.cast_le.mpr hle1
    have h2r : (B.val (f x) y : Rat) = (A.val x (g x y) : Rat) := by exact_mod_cast hge
    linarith

/-- `MAX SNP₀` signature for `MAX-3SAT` and `MAX-NAE-3SAT`: 6 binary clause-literal incidence
relations, 1 unary assignment predicate `S`, and 4 first-order variables `(c, x₁, x₂, x₃)`. -/
def max3satSig : MaxSNPSig := ⟨[2, 2, 2, 2, 2, 2], [1], 4⟩

private def cnf3HasLit (iPos iNeg : Nat) (xVar : Fin max3satSig.foArity) : QFForm max3satSig :=
  .or (.inAtom iPos [⟨0, by decide⟩, xVar]) (.inAtom iNeg [⟨0, by decide⟩, xVar])

private def cnf3LitTerm (iPos iNeg : Nat) (xVar : Fin max3satSig.foArity) : QFForm max3satSig :=
  .or
    (.and (.inAtom iPos [⟨0, by decide⟩, xVar]) (.exAtom 0 [xVar]))
    (.and (.inAtom iNeg [⟨0, by decide⟩, xVar]) (.not (.exAtom 0 [xVar])))

private def cnf3LitNegTerm (iPos iNeg : Nat) (xVar : Fin max3satSig.foArity) : QFForm max3satSig :=
  .or
    (.and (.inAtom iPos [⟨0, by decide⟩, xVar]) (.not (.exAtom 0 [xVar])))
    (.and (.inAtom iNeg [⟨0, by decide⟩, xVar]) (.exAtom 0 [xVar]))

private theorem qfform_in1 {sig : MaxSNPSig} (G : RelStruct sig) (S : List Bool) (xs : List Nat)
    (i : Nat) (a : Fin sig.foArity) :
    QFForm.eval G S xs (.inAtom i [a]) =
      (G.inputTables.getD i []).getD (xs.getD a.val 0) false := by
  simp [QFForm.eval, tupleIndex]

private theorem qfform_in2 {sig : MaxSNPSig} (G : RelStruct sig) (S : List Bool) (xs : List Nat)
    (i : Nat) (a b : Fin sig.foArity) :
    QFForm.eval G S xs (.inAtom i [a, b]) =
      (G.inputTables.getD i []).getD (tupleIndex G.univSize [xs.getD a.val 0, xs.getD b.val 0]) false := rfl

private theorem qfform_ex1 {sig : MaxSNPSig} (G : RelStruct sig) (S : List Bool) (xs : List Nat)
    (j : Nat) (a : Fin sig.foArity) :
    QFForm.eval G S xs (.exAtom j [a]) =
      S.getD (existOffset sig j G.univSize + xs.getD a.val 0) false := by
  simp [QFForm.eval, tupleIndex]

private theorem qfform_not {sig : MaxSNPSig} (G : RelStruct sig) (S : List Bool) (xs : List Nat)
    (φ : QFForm sig) : QFForm.eval G S xs (.not φ) = !QFForm.eval G S xs φ := rfl

private theorem qfform_and {sig : MaxSNPSig} (G : RelStruct sig) (S : List Bool) (xs : List Nat)
    (φ ψ : QFForm sig) :
    QFForm.eval G S xs (.and φ ψ) = (QFForm.eval G S xs φ && QFForm.eval G S xs ψ) := rfl

private theorem qfform_or {sig : MaxSNPSig} (G : RelStruct sig) (S : List Bool) (xs : List Nat)
    (φ ψ : QFForm sig) :
    QFForm.eval G S xs (.or φ ψ) = (QFForm.eval G S xs φ || QFForm.eval G S xs ψ) := rfl

/-- Quantifier-free formula defining `MAX-3SAT` inside `MAX SNP₀`. -/
def max3satForm : QFForm max3satSig :=
  .and
    (.and (cnf3HasLit 0 1 ⟨1, by decide⟩)
      (.and (cnf3HasLit 2 3 ⟨2, by decide⟩) (cnf3HasLit 4 5 ⟨3, by decide⟩)))
    (.or (cnf3LitTerm 0 1 ⟨1, by decide⟩)
      (.or (cnf3LitTerm 2 3 ⟨2, by decide⟩) (cnf3LitTerm 4 5 ⟨3, by decide⟩)))

/-- Quantifier-free formula defining `MAX-NAE-3SAT` inside `MAX SNP₀`. -/
def maxNAE3satForm : QFForm max3satSig :=
  .and
    (.and (cnf3HasLit 0 1 ⟨1, by decide⟩)
      (.and (cnf3HasLit 2 3 ⟨2, by decide⟩) (cnf3HasLit 4 5 ⟨3, by decide⟩)))
    (.and
      (.or (cnf3LitTerm 0 1 ⟨1, by decide⟩)
        (.or (cnf3LitTerm 2 3 ⟨2, by decide⟩) (cnf3LitTerm 4 5 ⟨3, by decide⟩)))
      (.or (cnf3LitNegTerm 0 1 ⟨1, by decide⟩)
        (.or (cnf3LitNegTerm 2 3 ⟨2, by decide⟩) (cnf3LitNegTerm 4 5 ⟨3, by decide⟩))))

/-- Canonical `MAX SNP₀` version of `MAX-3SAT`. -/
def max3satMaxSNP0 : MaxOptProblem := maxSNP0Problem max3satSig max3satForm

/-- Canonical `MAX SNP₀` version of `MAX-NAE-3SAT`. -/
def maxNAE3satMaxSNP0 : MaxOptProblem := maxSNP0Problem max3satSig maxNAE3satForm

private def polyTime_relStruct {γ : Type} {sig : MaxSNPSig} {cg : ValCodec γ}
    {nFn : γ → Nat} {tabsFn : γ → List (List Bool)} (mkG : γ → RelStruct sig)
    (hn_eq : ∀ e, (mkG e).univSize = nFn e)
    (htabs_eq : ∀ e, (mkG e).inputTables = tabsFn e)
    (hn : PolyTime cg codecNat nFn)
    (hle : ∀ e, nFn e ≤ (cg.encode e).size)
    (htabs : PolyTime cg (codecList (codecList codecBool)) tabsFn) :
    PolyTime cg (relStructCodec sig) mkG :=
  let hrep := polyTime_replicate (ca := codecBool) 1 1 false hn fun e => by
    have := hle e; simp only [Nat.one_mul, Nat.pow_one]; omega
  let h := polyTime_pair hrep htabs
  ⟨h.prog, fun e => by
    have hs := h.spec e
    have hfst : (codecList codecBool).encode (List.replicate (nFn e) false) =
        codecUnaryNat.encode (nFn e) := by
      simp [codecList, codecUnaryNat, List.map_replicate, codecBool]
    simp only [codecProd, hfst] at hs
    simpa [relStructCodec, hn_eq e, htabs_eq e] using hs⟩

private def tripleSel (idx : Nat) (t : Lit × Lit × Lit) : Lit :=
  match idx with
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

private def polyTime_tripleSel {γ : Type} {cg : ValCodec γ} (idx : Nat)
    {ht : γ → Lit × Lit × Lit} (pt : PolyTime cg (codecProd codecLit (codecProd codecLit codecLit)) ht) :
    PolyTime cg codecLit (fun e => tripleSel idx (ht e)) :=
  match idx with
  | 0 => polyTime_fst pt
  | 1 => polyTime_fst (polyTime_snd pt)
  | _ + 2 => polyTime_snd (polyTime_snd pt)

private def cnf3LitPred (x : CNF3Inst) (idx : Nat) (negFlag : Bool) (c v : Nat) : Bool :=
  if hc : c < x.clauses.length then
    let l := tripleSel idx (x.clauses[c]).toTriple
    decide (l.var = v) && decide (l.neg = negFlag)
  else false

private def cnf3ToStruct (x : CNF3Inst) : RelStruct max3satSig where
  univSize := max x.numVars x.clauses.length
  inputTables :=
    [makeBinaryTable (max x.numVars x.clauses.length) (cnf3LitPred x 0 false),
     makeBinaryTable (max x.numVars x.clauses.length) (cnf3LitPred x 0 true),
     makeBinaryTable (max x.numVars x.clauses.length) (cnf3LitPred x 1 false),
     makeBinaryTable (max x.numVars x.clauses.length) (cnf3LitPred x 1 true),
     makeBinaryTable (max x.numVars x.clauses.length) (cnf3LitPred x 2 false),
     makeBinaryTable (max x.numVars x.clauses.length) (cnf3LitPred x 2 true)]
  tables_len := rfl
  tables_wf i := by
    rcases i with ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [max3satSig, makeBinaryTable_length, Nat.pow_two]
    | k + 6 => simp [max3satSig] at hk

private def cnf3LitPredPoly (idx : Nat) (negFlag : Bool) :
    PolyTime (codecProd codecCNF3Inst (codecProd codecNat codecNat)) codecBool
      (fun q => cnf3LitPred q.1 idx negFlag q.2.1 q.2.2) :=
  let hx := polyTime_fst (polyTime_id (codecProd codecCNF3Inst (codecProd codecNat codecNat)))
  let hc := polyTime_fst (polyTime_snd (polyTime_id _))
  let hv := polyTime_snd (polyTime_snd (polyTime_id _))
  let hcls := polyTime_comp cnf3ClausesPoly hx
  let hlt := polyTime_natLt hc (polyTime_listLen hcls)
  let htri := polyTime_comp clause3TriplePoly
    (polyTime_listGetD (.c1 ⟨0, false⟩) hcls hc)
  let hlit := polyTime_tripleSel idx htri
  let hmatch := polyTime_boolAnd
    (polyTime_eq (polyTime_comp litVarPoly hlit) hv)
    (polyTime_eq (polyTime_comp litNegPoly hlit) (polyTime_const _ codecBool negFlag))
  let h := polyTime_ite hlt hmatch (polyTime_const _ codecBool false)
  ⟨h.prog, fun q => by
    have hs := h.spec q
    rw [hs]
    congr 1
    dsimp only [cnf3LitPred]
    by_cases hc_lt : q.2.1 < q.1.clauses.length
    · simp [hc_lt, List.getD_eq_getElem?_getD]
    · simp [hc_lt]⟩

private def cnf3ToStructPoly : PolyTime codecCNF3Inst (relStructCodec max3satSig) cnf3ToStruct :=
  let hn := polyTime_natMax cnf3NumVarsPoly (polyTime_listLen cnf3ClausesPoly)
  let hle : ∀ x : CNF3Inst, max x.numVars x.clauses.length ≤ (codecCNF3Inst.encode x).size := fun x =>
    Nat.max_le.mpr ⟨(cnf3Inst_size_bounds x).1.le, (cnf3Inst_size_bounds x).2.le⟩
  let mk (idx : Nat) (negFlag : Bool) :=
    polyTime_makeBinaryTable (pred := fun x c v => cnf3LitPred x idx negFlag c v)
      hn hle (cnf3LitPredPoly idx negFlag)
  let htabs := polyTime_listCons (mk 0 false) (polyTime_listCons (mk 0 true)
    (polyTime_listCons (mk 1 false) (polyTime_listCons (mk 1 true)
      (polyTime_listCons (mk 2 false) (polyTime_listCons (mk 2 true)
        (polyTime_const _ (codecList (codecList codecBool)) []))))))
  polyTime_relStruct cnf3ToStruct (fun _ => rfl) (fun _ => rfl) hn hle htabs

private theorem cnf3ToStruct_hasLit_iff (x : CNF3Inst) (idx : Nat) (c v : Nat)
    (_ : c < max x.numVars x.clauses.length) (_ : v < max x.numVars x.clauses.length) :
    (cnf3LitPred x idx false c v || cnf3LitPred x idx true c v) = true ↔
      ∃ _ : c < x.clauses.length, (tripleSel idx (x.clauses[c]).toTriple).var = v := by
  dsimp only [cnf3LitPred]
  split_ifs with hlt
  · cases (tripleSel idx (x.clauses[c]).toTriple).neg <;> simp [hlt]
  · simp [hlt]

private theorem cnf3ToStruct_litVar_lt (x : CNF3Inst) (idx c : Nat) (hc : c < x.clauses.length) :
    (tripleSel idx (x.clauses[c]).toTriple).var < x.numVars := by
  have hm := x.vars_lt (x.clauses[c]) (List.getElem_mem hc)
  cases hcl : x.clauses[c] <;> rcases idx with _ | _ | _ <;>
    exact hm _ (by simp [hcl, Clause3.lits, tripleSel, Clause3.toTriple])

private theorem cnf3ToStruct_litTerm_eval (x : CNF3Inst) (S : List Bool) (idx c : Nat)
    (hc : c < x.clauses.length) :
    let v := (tripleSel idx (x.clauses[c]).toTriple).var
    ((cnf3LitPred x idx false c v && S.getD v false) ||
      (cnf3LitPred x idx true c v && !(S.getD v false))) =
      (tripleSel idx (x.clauses[c]).toTriple).eval (S.take x.numVars) ∧
    ((cnf3LitPred x idx false c v && !(S.getD v false)) ||
      (cnf3LitPred x idx true c v && S.getD v false)) =
      !(tripleSel idx (x.clauses[c]).toTriple).eval (S.take x.numVars) := by
  dsimp only [cnf3LitPred, Lit.eval]
  have htake : (S.take x.numVars).getD (tripleSel idx (x.clauses[c]).toTriple).var false =
      S.getD (tripleSel idx (x.clauses[c]).toTriple).var false := by
    simp [List.getD_eq_getElem?_getD, cnf3ToStruct_litVar_lt x idx c hc]
  simp only [hc, ↓reduceDIte, decide_true, Bool.true_and, htake]
  cases (tripleSel idx (x.clauses[c]).toTriple).neg <;>
    cases S.getD (tripleSel idx (x.clauses[c]).toTriple).var false <;> simp

private theorem cnf3Form_eval_triple (x : CNF3Inst) (S : List Bool) (isNAE : Bool)
    (c v1 v2 v3 : Nat) (hcn : c < max x.numVars x.clauses.length)
    (hv1 : v1 < max x.numVars x.clauses.length) (hv2 : v2 < max x.numVars x.clauses.length)
    (hv3 : v3 < max x.numVars x.clauses.length) :
    (if isNAE then maxNAE3satForm else max3satForm).eval (cnf3ToStruct x) S [c, v1, v2, v3] =
      (((cnf3LitPred x 0 false c v1 || cnf3LitPred x 0 true c v1) &&
          ((cnf3LitPred x 1 false c v2 || cnf3LitPred x 1 true c v2) &&
            (cnf3LitPred x 2 false c v3 || cnf3LitPred x 2 true c v3))) &&
        let t1 := (cnf3LitPred x 0 false c v1 && S.getD v1 false) ||
          (cnf3LitPred x 0 true c v1 && !(S.getD v1 false))
        let t2 := (cnf3LitPred x 1 false c v2 && S.getD v2 false) ||
          (cnf3LitPred x 1 true c v2 && !(S.getD v2 false))
        let t3 := (cnf3LitPred x 2 false c v3 && S.getD v3 false) ||
          (cnf3LitPred x 2 true c v3 && !(S.getD v3 false))
        if isNAE then
          (t1 || t2 || t3) &&
            (((cnf3LitPred x 0 false c v1 && !(S.getD v1 false)) ||
                (cnf3LitPred x 0 true c v1 && S.getD v1 false)) ||
              ((cnf3LitPred x 1 false c v2 && !(S.getD v2 false)) ||
                (cnf3LitPred x 1 true c v2 && S.getD v2 false)) ||
              ((cnf3LitPred x 2 false c v3 && !(S.getD v3 false)) ||
                (cnf3LitPred x 2 true c v3 && S.getD v3 false)))
        else t1 || t2 || t3) := by
  set n := max x.numVars x.clauses.length
  have hu : (cnf3ToStruct x).univSize = n := rfl
  have htabs : (cnf3ToStruct x).inputTables =
      [makeBinaryTable n (cnf3LitPred x 0 false), makeBinaryTable n (cnf3LitPred x 0 true),
       makeBinaryTable n (cnf3LitPred x 1 false), makeBinaryTable n (cnf3LitPred x 1 true),
       makeBinaryTable n (cnf3LitPred x 2 false), makeBinaryTable n (cnf3LitPred x 2 true)] := rfl
  have hoff : existOffset max3satSig 0 n = 0 := by simp [existOffset, max3satSig]
  cases isNAE <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, max3satForm, maxNAE3satForm, cnf3HasLit, cnf3LitTerm,
      cnf3LitNegTerm, qfform_not, qfform_and, qfform_or, qfform_in2, qfform_ex1, hu, htabs,
      List.getD_cons_zero, List.getD_cons_succ, hoff, Nat.zero_add, makeBinaryTable_getD _ hcn hv1,
      makeBinaryTable_getD _ hcn hv2, makeBinaryTable_getD _ hcn hv3]; simp only [Bool.and_assoc, Bool.or_assoc])

private def takePrefixPoly {γ : Type} {cg : ValCodec γ} {nFn : γ → Nat} (hn : PolyTime cg codecNat nFn) :
    PolyTime (codecProd cg (codecList codecBool)) (codecList codecBool) (fun p => p.2.take (nFn p.1)) :=
  let hS := polyTime_snd (polyTime_id (codecProd cg (codecList codecBool)))
  let hrange := polyTime_rangeBounded 1 1
    (polyTime_natMin (polyTime_comp hn (polyTime_fst (polyTime_id _))) (polyTime_listLen hS)) fun p => by
      change min (nFn p.1) p.2.length ≤ 1 * (((codecProd cg (codecList codecBool)).encode p).size + 1) ^ 1
      have hs := codecList_length_lt_size codecBool p.2
      simp only [codecProd, Val.size, Nat.one_mul, Nat.pow_one]; exact le_trans (min_le_right _ _) (by omega)
  let h := polyTime_listMap (f := fun p i => p.2.getD i false) hrange
    (polyTime_listGetD false (polyTime_comp hS (polyTime_fst (polyTime_id _))) (polyTime_snd (polyTime_id _)))
  ⟨h.prog, fun p => by
    have htake : (List.range (min (nFn p.1) p.2.length)).map (fun i => p.2.getD i false) = p.2.take (nFn p.1) := by
      refine List.ext_getElem (by simp) fun i hi1 _ => ?_
      have hlt : i < p.2.length := by simp at hi1; omega
      simp [List.getD_eq_getElem?_getD, hlt]
    exact (h.spec p).trans (congrArg (codecList codecBool).encode htake)⟩

private def padFalse (n total : Nat) (a : List Bool) : List Bool := a ++ List.replicate (total - n) false

private theorem take_pad_valid (n total : Nat) (hle : n ≤ total) (a S : List Bool)
    (ha : a.length = n) (hS : S.length = total) :
    (S.take n).length = n ∧ (padFalse n total a).length = total ∧ (padFalse n total a).take n = a :=
  ⟨by rw [List.length_take]; exact min_eq_left (by omega), by simp [padFalse, ha]; omega, by simp [padFalse, ha]⟩

private theorem list_countP_eq_range {α : Type} (d : α) (cs : List α) (P : α → Bool) :
    cs.countP P = (List.range cs.length).countP fun c => P (cs.getD c d) := by
  induction cs with
  | nil => simp
  | cons _ _ ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_cons, List.countP_map]
      simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, ih]

private theorem cnf3ToStruct_count_eq (x : CNF3Inst) (S : List Bool) (isNAE : Bool) :
    maxSNP0Val max3satSig (if isNAE then maxNAE3satForm else max3satForm) (cnf3ToStruct x) S =
      if isNAE then maxNAE3SAT.val x (S.take x.numVars) else max3SAT.val x (S.take x.numVars) := by
  set n := max x.numVars x.clauses.length
  have hclauses : (if isNAE then maxNAE3SAT.val x (S.take x.numVars) else max3SAT.val x (S.take x.numVars)) =
      (List.range x.clauses.length).countP fun c =>
        if isNAE then Clause3.evalNAE (S.take x.numVars) (x.clauses.getD c (.c1 ⟨0, false⟩))
        else Clause3.eval (S.take x.numVars) (x.clauses.getD c (.c1 ⟨0, false⟩)) := by
    cases isNAE <;> simp only [Bool.false_eq_true, ↓reduceIte, max3SAT, maxNAE3SAT] <;>
      exact list_countP_eq_range (Clause3.c1 ⟨0, false⟩) _ _
  rw [hclauses]; dsimp only [maxSNP0Val]
  let idxFn := fun c : Nat => if hc : c < x.clauses.length then
    let t := (x.clauses[c]).toTriple; tupleIndex n [c, t.1.var, t.2.1.var, t.2.2.var] else 0
  have huniv : (cnf3ToStruct x).univSize = n := rfl
  refine countP_range_bij idxFn (fun t => t % n) ?_ ?_
  · intro c hc
    have hcn : c < n := lt_of_lt_of_le hc (le_max_right _ _)
    have hv1 : (tripleSel 0 (x.clauses[c]).toTriple).var < n :=
      lt_of_lt_of_le (cnf3ToStruct_litVar_lt x 0 c hc) (le_max_left _ _)
    have hv2 : (tripleSel 1 (x.clauses[c]).toTriple).var < n :=
      lt_of_lt_of_le (cnf3ToStruct_litVar_lt x 1 c hc) (le_max_left _ _)
    have hv3 : (tripleSel 2 (x.clauses[c]).toTriple).var < n :=
      lt_of_lt_of_le (cnf3ToStruct_litVar_lt x 2 c hc) (le_max_left _ _)
    have hxs_lt : ∀ u ∈ [c, (x.clauses[c]).toTriple.1.var,
        (x.clauses[c]).toTriple.2.1.var, (x.clauses[c]).toTriple.2.2.var], u < n := by
      intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simpa [tripleSel]
    have hlt_pow : idxFn c < n ^ max3satSig.foArity := by
      simpa [idxFn, hc, max3satSig] using tupleIndex_lt_pow n [c, _, _, _] hxs_lt
    have hmod : idxFn c % n = c := by
      simp only [idxFn, hc, ↓reduceDIte, tupleIndex]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcn]
    have htup : tupleOfIndex n max3satSig.foArity (idxFn c) =
        [c, (x.clauses[c]).toTriple.1.var, (x.clauses[c]).toTriple.2.1.var, (x.clauses[c]).toTriple.2.2.var] := by
      simpa [idxFn, hc, max3satSig] using tupleOfIndex_tupleIndex n [c, _, _, _] hxs_lt
    have hget_c : x.clauses.getD c (.c1 ⟨0, false⟩) = x.clauses[c] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
    refine ⟨hlt_pow, hmod, ?_⟩
    rw [huniv, htup, hget_c, cnf3Form_eval_triple x S isNAE c (x.clauses[c]).toTriple.1.var
      (x.clauses[c]).toTriple.2.1.var (x.clauses[c]).toTriple.2.2.var hcn hv1 hv2 hv3]
    have ht1 := cnf3ToStruct_litTerm_eval x S 0 c hc
    have ht2 := cnf3ToStruct_litTerm_eval x S 1 c hc; have ht3 := cnf3ToStruct_litTerm_eval x S 2 c hc
    have hh1 := (cnf3ToStruct_hasLit_iff x 0 c _ hcn hv1).mpr ⟨hc, rfl⟩
    have hh2 := (cnf3ToStruct_hasLit_iff x 1 c _ hcn hv2).mpr ⟨hc, rfl⟩
    have hh3 := (cnf3ToStruct_hasLit_iff x 2 c _ hcn hv3).mpr ⟨hc, rfl⟩
    simp only [tripleSel] at ht1 ht2 ht3 hh1 hh2 hh3
    simp only [hh1, hh2, hh3, Bool.true_and, ht1.1, ht2.1, ht3.1, ht1.2, ht2.2, ht3.2]
    cases isNAE <;> simp [Clause3.eval, Clause3.evalNAE]
  · intro t ht hpt; rw [huniv] at ht hpt
    have hn_pos : 0 < n := by rcases Nat.eq_zero_or_pos n with hn0 | hn0 <;> [simp [hn0, max3satSig] at ht; exact hn0]
    have hlt := tupleOfIndex_lt hn_pos max3satSig.foArity t
    set c := t % n; set v1 := (t / n) % n; set v2 := ((t / n) / n) % n; set v3 := (((t / n) / n) / n) % n
    have htup : tupleOfIndex n max3satSig.foArity t = [c, v1, v2, v3] := rfl
    have hcn := hlt c (by simp [htup]); have hv1 := hlt v1 (by simp [htup])
    have hv2 := hlt v2 (by simp [htup]); have hv3 := hlt v3 (by simp [htup])
    rw [htup, cnf3Form_eval_triple x S isNAE c v1 v2 v3 hcn hv1 hv2 hv3] at hpt
    simp only [Bool.and_eq_true] at hpt
    rcases (cnf3ToStruct_hasLit_iff x 0 c v1 hcn hv1).mp hpt.1.1 with ⟨hc, e1⟩
    rcases (cnf3ToStruct_hasLit_iff x 1 c v2 hcn hv2).mp hpt.1.2.1 with ⟨_, e2⟩
    rcases (cnf3ToStruct_hasLit_iff x 2 c v3 hcn hv3).mp hpt.1.2.2 with ⟨_, e3⟩
    have hback := tupleIndex_tupleOfIndex n max3satSig.foArity t ht
    rw [htup, ← e1, ← e2, ← e3] at hback
    exact ⟨hc, by simp only [idxFn, hc, ↓reduceDIte]; simpa [tripleSel] using hback⟩

private theorem cnf3ToStruct_lred_bwd (isNAE : Bool) (x : CNF3Inst) (S : List Bool)
    (hS : (maxSNP0Problem max3satSig (if isNAE then maxNAE3satForm else max3satForm)).valid (cnf3ToStruct x) S = true) :
    (S.take x.numVars).length = x.numVars ∧
      maxSNP0Val max3satSig (if isNAE then maxNAE3satForm else max3satForm) (cnf3ToStruct x) S =
        if isNAE then maxNAE3SAT.val x (S.take x.numVars) else max3SAT.val x (S.take x.numVars) := by
  have hlen : S.length = max x.numVars x.clauses.length := by
    simpa [maxSNP0Problem, totalSBits, max3satSig, cnf3ToStruct] using hS
  rw [List.length_take, min_eq_left (hlen ▸ le_max_left _ _)]
  exact ⟨rfl, cnf3ToStruct_count_eq x S isNAE⟩

private theorem cnf3ToStruct_lred_fwd (isNAE : Bool) (x : CNF3Inst) (a : List Bool)
    (ha : a.length = x.numVars) :
    (maxSNP0Problem max3satSig (if isNAE then maxNAE3satForm else max3satForm)).valid (cnf3ToStruct x)
        (padFalse x.numVars (max x.numVars x.clauses.length) a) = true ∧
      (if isNAE then maxNAE3SAT.val x a else max3SAT.val x a) =
        maxSNP0Val max3satSig (if isNAE then maxNAE3satForm else max3satForm) (cnf3ToStruct x)
          (padFalse x.numVars (max x.numVars x.clauses.length) a) := by
  have ⟨_, hp1, hp2⟩ := take_pad_valid x.numVars (max x.numVars x.clauses.length)
    (le_max_left _ _) a (List.replicate (max x.numVars x.clauses.length) false) ha (by simp)
  have hc := cnf3ToStruct_count_eq x (padFalse x.numVars (max x.numVars x.clauses.length) a) isNAE
  rw [hp2] at hc
  refine ⟨?_, hc.symm⟩
  dsimp only [maxSNP0Problem]; simp only [totalSBits, max3satSig, cnf3ToStruct, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_one, decide_eq_true_eq]
  exact hp1

/-- Explicit `(1, 1)` `L`-reduction from `MAX-3SAT` to `max3satMaxSNP0`. -/
def max3SAT_lReduces_to_maxSNP0 : LReduction max3SAT max3satMaxSNP0 1 1 :=
  lReduction_unit_of_equiv cnf3ToStruct cnf3ToStructPoly
    (fun (x : CNF3Inst) (S : List Bool) => S.take x.numVars) (takePrefixPoly cnf3NumVarsPoly)
    (fun x a => padFalse x.numVars (max x.numVars x.clauses.length) a)
    (fun x S hS => by
      have ⟨h1, h2⟩ := cnf3ToStruct_lred_bwd false x S hS
      exact ⟨by simpa [max3SAT] using h1, by simpa [max3satMaxSNP0, maxSNP0Problem, max3SAT] using h2⟩)
    (fun x a ha => by
      have ⟨h1, h2⟩ := cnf3ToStruct_lred_fwd false x a (by simpa [max3SAT] using ha)
      exact ⟨h1, by simpa [max3satMaxSNP0, maxSNP0Problem, max3SAT] using h2⟩)

/-- Explicit `(1, 1)` `L`-reduction from `MAX-NAE-3SAT` to `maxNAE3satMaxSNP0`. -/
def maxNAE3SAT_lReduces_to_maxSNP0 : LReduction maxNAE3SAT maxNAE3satMaxSNP0 1 1 :=
  lReduction_unit_of_equiv cnf3ToStruct cnf3ToStructPoly
    (fun (x : CNF3Inst) (S : List Bool) => S.take x.numVars) (takePrefixPoly cnf3NumVarsPoly)
    (fun x a => padFalse x.numVars (max x.numVars x.clauses.length) a)
    (fun x S hS => by
      have ⟨h1, h2⟩ := cnf3ToStruct_lred_bwd true x S hS
      exact ⟨by simpa [maxNAE3SAT] using h1, by simpa [maxNAE3satMaxSNP0, maxSNP0Problem, maxNAE3SAT] using h2⟩)
    (fun x a ha => by
      have ⟨h1, h2⟩ := cnf3ToStruct_lred_fwd true x a (by simpa [maxNAE3SAT] using ha)
      exact ⟨h1, by simpa [maxNAE3satMaxSNP0, maxSNP0Problem, maxNAE3SAT] using h2⟩)

/-- `MAX-3SAT` belongs to `MAX SNP`. -/
def max3SAT_inMaxSNP : InMaxSNP max3SAT :=
  ⟨max3satSig, max3satForm, 1, 1, max3SAT_lReduces_to_maxSNP0⟩

/-- `MAX-NAE-3SAT` belongs to `MAX SNP`. -/
def maxNAE3SAT_inMaxSNP : InMaxSNP maxNAE3SAT :=
  ⟨max3satSig, maxNAE3satForm, 1, 1, maxNAE3SAT_lReduces_to_maxSNP0⟩

/-- `MAX-E3SAT` belongs to `MAX SNP`. -/
def maxE3SAT_inMaxSNP : InMaxSNP maxE3SAT :=
  lReduction_inMaxSNP maxE3SAT_lReduces_to_max3SAT max3SAT_inMaxSNP

/-- `MAX-3SAT(B)` belongs to `MAX SNP` for every bound `B`. -/
def max3SATB_inMaxSNP (B : Nat) : InMaxSNP (max3SATB B) :=
  lReduction_inMaxSNP (max3SATB_lReduces_to_max3SAT B) max3SAT_inMaxSNP

/-- `MAX SNP₀` signature for `MAX-2SAT`: 4 binary clause-literal incidence relations, 1 unary
assignment predicate `S`, and 3 first-order variables `(c, x₁, x₂)`. -/
def max2satSig : MaxSNPSig := ⟨[2, 2, 2, 2], [1], 3⟩

private def cnf2HasLit (iPos iNeg : Nat) (xVar : Fin max2satSig.foArity) : QFForm max2satSig :=
  .or (.inAtom iPos [⟨0, by decide⟩, xVar]) (.inAtom iNeg [⟨0, by decide⟩, xVar])

private def cnf2LitTerm (iPos iNeg : Nat) (xVar : Fin max2satSig.foArity) : QFForm max2satSig :=
  .or (.and (.inAtom iPos [⟨0, by decide⟩, xVar]) (.exAtom 0 [xVar]))
      (.and (.inAtom iNeg [⟨0, by decide⟩, xVar]) (.not (.exAtom 0 [xVar])))

/-- Quantifier-free formula defining `MAX-2SAT` inside `MAX SNP₀`. -/
def max2satForm : QFForm max2satSig :=
  .and (.and (cnf2HasLit 0 1 ⟨1, by decide⟩) (cnf2HasLit 2 3 ⟨2, by decide⟩))
       (.or (cnf2LitTerm 0 1 ⟨1, by decide⟩) (cnf2LitTerm 2 3 ⟨2, by decide⟩))

/-- Canonical `MAX SNP₀` version of `MAX-2SAT`. -/
def max2satMaxSNP0 : MaxOptProblem := maxSNP0Problem max2satSig max2satForm

private def cnf2LitPred (x : CNF2Inst) (second : Bool) (negFlag : Bool) (c v : Nat) : Bool :=
  if hc : c < x.clauses.length then
    let l := if second then x.clauses[c].l2 else x.clauses[c].l1
    decide (l.var = v) && decide (l.neg = negFlag)
  else false

private def cnf2ToStruct (x : CNF2Inst) : RelStruct max2satSig where
  univSize := max x.numVars x.clauses.length
  inputTables :=
    [makeBinaryTable (max x.numVars x.clauses.length) (cnf2LitPred x false false),
     makeBinaryTable (max x.numVars x.clauses.length) (cnf2LitPred x false true),
     makeBinaryTable (max x.numVars x.clauses.length) (cnf2LitPred x true false),
     makeBinaryTable (max x.numVars x.clauses.length) (cnf2LitPred x true true)]
  tables_len := rfl
  tables_wf i := by
    rcases i with ⟨k, hk⟩; match k with
    | 0 | 1 | 2 | 3 => simp [max2satSig, makeBinaryTable_length, Nat.pow_two]
    | k + 4 => simp [max2satSig] at hk

private def cnf2LitPredPoly (second negFlag : Bool) :
    PolyTime (codecProd codecCNF2Inst (codecProd codecNat codecNat)) codecBool
      (fun q => cnf2LitPred q.1 second negFlag q.2.1 q.2.2) :=
  let hx := polyTime_fst (polyTime_id (codecProd codecCNF2Inst (codecProd codecNat codecNat)))
  let hc := polyTime_fst (polyTime_snd (polyTime_id _))
  let hv := polyTime_snd (polyTime_snd (polyTime_id _))
  let hcls := polyTime_comp cnf2ClausesPoly hx
  let hcl := polyTime_listGetD ⟨⟨0, false⟩, ⟨0, false⟩⟩ hcls hc
  let hl : PolyTime (codecProd codecCNF2Inst (codecProd codecNat codecNat)) codecLit
      (fun (q : CNF2Inst × Nat × Nat) =>
        if second then (q.1.clauses.getD q.2.1 ⟨⟨0, false⟩, ⟨0, false⟩⟩).l2
        else (q.1.clauses.getD q.2.1 ⟨⟨0, false⟩, ⟨0, false⟩⟩).l1) :=
    if hs : second then
      let p : PolyTime codecClause2 codecLit Clause2.l2 := ⟨.snd, fun _ => rfl⟩
      let h := polyTime_comp p hcl
      ⟨h.prog, fun q => by simpa [hs] using h.spec q⟩
    else
      let p : PolyTime codecClause2 codecLit Clause2.l1 := ⟨.fst, fun _ => rfl⟩
      let h := polyTime_comp p hcl
      ⟨h.prog, fun q => by simpa [hs] using h.spec q⟩
  let hmatch := polyTime_boolAnd (polyTime_eq (polyTime_comp litVarPoly hl) hv)
    (polyTime_eq (polyTime_comp litNegPoly hl) (polyTime_const _ codecBool negFlag))
  let h := polyTime_ite (polyTime_natLt hc (polyTime_listLen hcls)) hmatch (polyTime_const _ codecBool false)
  ⟨h.prog, fun q => by
    rw [h.spec q]; congr 1; dsimp only [cnf2LitPred]
    by_cases hlt : q.2.1 < q.1.clauses.length <;> simp [hlt, List.getD_eq_getElem?_getD]⟩

private def cnf2ToStructPoly : PolyTime codecCNF2Inst (relStructCodec max2satSig) cnf2ToStruct :=
  let hn := polyTime_natMax cnf2NumVarsPoly (polyTime_listLen cnf2ClausesPoly)
  let hle : ∀ x : CNF2Inst, max x.numVars x.clauses.length ≤ (codecCNF2Inst.encode x).size := fun x =>
    Nat.max_le.mpr ⟨(cnf2Inst_size_bounds x).1.le, (cnf2Inst_size_bounds x).2.le⟩
  let mk (s nf : Bool) := polyTime_makeBinaryTable (pred := fun x c v => cnf2LitPred x s nf c v)
    hn hle (cnf2LitPredPoly s nf)
  polyTime_relStruct cnf2ToStruct (fun _ => rfl) (fun _ => rfl) hn hle
    (polyTime_listCons (mk false false) (polyTime_listCons (mk false true)
      (polyTime_listCons (mk true false) (polyTime_listCons (mk true true)
        (polyTime_const _ (codecList (codecList codecBool)) [])))))

private theorem cnf2Form_eval_triple (x : CNF2Inst) (S : List Bool) (c v1 v2 : Nat)
    (hcn : c < max x.numVars x.clauses.length)
    (hv1 : v1 < max x.numVars x.clauses.length) (hv2 : v2 < max x.numVars x.clauses.length) :
    max2satForm.eval (cnf2ToStruct x) S [c, v1, v2] =
      (((cnf2LitPred x false false c v1 || cnf2LitPred x false true c v1) &&
          (cnf2LitPred x true false c v2 || cnf2LitPred x true true c v2)) &&
        (((cnf2LitPred x false false c v1 && S.getD v1 false) ||
          (cnf2LitPred x false true c v1 && !(S.getD v1 false))) ||
         ((cnf2LitPred x true false c v2 && S.getD v2 false) ||
          (cnf2LitPred x true true c v2 && !(S.getD v2 false))))) := by
  set n := max x.numVars x.clauses.length
  have hu : (cnf2ToStruct x).univSize = n := rfl
  have htabs : (cnf2ToStruct x).inputTables =
      [makeBinaryTable n (cnf2LitPred x false false), makeBinaryTable n (cnf2LitPred x false true),
       makeBinaryTable n (cnf2LitPred x true false), makeBinaryTable n (cnf2LitPred x true true)] := rfl
  have ho : existOffset max2satSig 0 n = 0 := by simp [existOffset, max2satSig]
  simp only [max2satForm, cnf2HasLit, cnf2LitTerm, qfform_not, qfform_and, qfform_or, qfform_in2, qfform_ex1,
    List.getD_cons_zero, List.getD_cons_succ, hu, htabs, ho, Nat.zero_add,
    makeBinaryTable_getD _ hcn hv1, makeBinaryTable_getD _ hcn hv2]

private theorem cnf2ToStruct_count_eq (x : CNF2Inst) (S : List Bool) :
    maxSNP0Val max2satSig max2satForm (cnf2ToStruct x) S = max2SAT.val x (S.take x.numVars) := by
  set n := max x.numVars x.clauses.length; dsimp only [maxSNP0Val, max2SAT]
  rw [list_countP_eq_range (⟨⟨0, false⟩, ⟨0, false⟩⟩ : Clause2) x.clauses (Clause2.eval (S.take x.numVars))]
  let idxFn := fun c : Nat => if hc : c < x.clauses.length then
    tupleIndex n [c, x.clauses[c].l1.var, x.clauses[c].l2.var] else 0
  have huniv : (cnf2ToStruct x).univSize = n := rfl
  have hasLit : ∀ (s : Bool) (c v : Nat) (_ : c < n) (_ : v < n),
      (cnf2LitPred x s false c v || cnf2LitPred x s true c v) = true ↔
        ∃ _ : c < x.clauses.length, (if s then x.clauses[c].l2 else x.clauses[c].l1).var = v :=
    fun s c v _ _ => by
      dsimp only [cnf2LitPred]; by_cases hlt : c < x.clauses.length
      · simp only [hlt, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        cases (if s then x.clauses[c].l2 else x.clauses[c].l1).neg <;> simp
      · simp [hlt]
  refine countP_range_bij idxFn (fun t => t % n) ?_ ?_
  · intro c hc; have hlt := x.vars_lt x.clauses[c] (List.getElem_mem hc)
    have hcn : c < n := lt_of_lt_of_le hc (le_max_right _ _)
    have hv1 : x.clauses[c].l1.var < n := lt_of_lt_of_le hlt.1 (le_max_left _ _)
    have hv2 : x.clauses[c].l2.var < n := lt_of_lt_of_le hlt.2 (le_max_left _ _)
    have hxs : ∀ u ∈ [c, x.clauses[c].l1.var, x.clauses[c].l2.var], u < n := fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl <;> assumption
    have htup : tupleOfIndex n max2satSig.foArity (idxFn c) = [c, x.clauses[c].l1.var, x.clauses[c].l2.var] := by
      simpa [idxFn, hc, max2satSig] using tupleOfIndex_tupleIndex n [c, _, _] hxs
    have hgetc : x.clauses.getD c ⟨⟨0, false⟩, ⟨0, false⟩⟩ = x.clauses[c] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
    refine ⟨by simpa [idxFn, hc, max2satSig, huniv] using tupleIndex_lt_pow n [c, _, _] hxs,
      by simp only [idxFn, hc, ↓reduceDIte, tupleIndex]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcn], ?_⟩
    rw [huniv, htup, hgetc, cnf2Form_eval_triple x S c _ _ hcn hv1 hv2]
    have hev : ∀ (s : Bool) (l : Lit) (hl : l = if s then x.clauses[c].l2 else x.clauses[c].l1)
        (hlv : l.var < x.numVars),
        ((cnf2LitPred x s false c l.var && S.getD l.var false) ||
          (cnf2LitPred x s true c l.var && !S.getD l.var false)) = l.eval (S.take x.numVars) := fun s l hl hlv => by
      dsimp only [cnf2LitPred, Lit.eval]
      have htk : (S.take x.numVars).getD l.var false = S.getD l.var false := by simp [List.getD_eq_getElem?_getD, hlv]
      simp only [hc, ↓reduceDIte, ← hl, decide_true, Bool.true_and, htk]
      cases l.neg <;> cases S.getD l.var false <;> simp
    rw [(hasLit false c _ hcn hv1).mpr ⟨hc, rfl⟩, (hasLit true c _ hcn hv2).mpr ⟨hc, rfl⟩, Bool.true_and,
      hev false x.clauses[c].l1 rfl hlt.1, hev true x.clauses[c].l2 rfl hlt.2]; rfl
  · intro t ht hpt; rw [huniv] at ht hpt
    have hn_pos : 0 < n := by rcases Nat.eq_zero_or_pos n with hn0 | hn0 <;> [simp [hn0, max2satSig] at ht; exact hn0]
    have hlt := tupleOfIndex_lt hn_pos max2satSig.foArity t
    have htup : tupleOfIndex n max2satSig.foArity t = [t % n, (t / n) % n, ((t / n) / n) % n] := rfl
    have hcn := hlt (t % n) (by simp [htup])
    have hv1 := hlt ((t / n) % n) (by simp [htup])
    have hv2 := hlt (((t / n) / n) % n) (by simp [htup])
    rw [htup, cnf2Form_eval_triple x S (t % n) ((t / n) % n) (((t / n) / n) % n) hcn hv1 hv2,
      Bool.and_eq_true, Bool.and_eq_true] at hpt
    rcases (hasLit false _ _ hcn hv1).mp hpt.1.1 with ⟨hc, e1⟩
    rcases (hasLit true _ _ hcn hv2).mp hpt.1.2 with ⟨_, e2⟩
    have hback := tupleIndex_tupleOfIndex n max2satSig.foArity t ht; rw [htup] at hback
    exact ⟨hc, by simp only [idxFn, hc, ↓reduceDIte]; simpa [← e1, ← e2] using hback⟩

/-- Explicit `(1, 1)` `L`-reduction from `MAX-2SAT` to `max2satMaxSNP0`. -/
def max2SAT_lReduces_to_maxSNP0 : LReduction max2SAT max2satMaxSNP0 1 1 :=
  lReduction_unit_of_equiv cnf2ToStruct cnf2ToStructPoly (fun (x : CNF2Inst) (S : List Bool) => S.take x.numVars)
    (takePrefixPoly cnf2NumVarsPoly) (fun x a => padFalse x.numVars (max x.numVars x.clauses.length) a)
    (fun x S hS => by
      let x' : CNF2Inst := x; let S' : List Bool := S
      have hlen : S'.length = max x'.numVars x'.clauses.length := by
        simpa [max2satMaxSNP0, maxSNP0Problem, totalSBits, max2satSig, cnf2ToStruct] using hS
      refine ⟨by dsimp only [max2SAT]; simp only [decide_eq_true_eq]
                 change (S'.take x'.numVars).length = x'.numVars; rw [List.length_take]
                 exact min_eq_left (hlen ▸ le_max_left _ _),
        by simpa [max2satMaxSNP0, maxSNP0Problem, max2SAT] using cnf2ToStruct_count_eq x' S'⟩)
    (fun x a ha => by
      have ha' : (a : List Bool).length = x.numVars := by simpa [max2SAT] using ha
      have ⟨_, hp1, hp2⟩ := take_pad_valid x.numVars (max x.numVars x.clauses.length)
        (le_max_left _ _) a (List.replicate (max x.numVars x.clauses.length) false) ha' (by simp)
      have hc := cnf2ToStruct_count_eq x (padFalse x.numVars (max x.numVars x.clauses.length) a)
      rw [hp2] at hc
      exact ⟨by dsimp only [max2satMaxSNP0, maxSNP0Problem]; simp [totalSBits, max2satSig, cnf2ToStruct]; exact hp1,
        by simpa [max2satMaxSNP0, maxSNP0Problem, max2SAT] using hc.symm⟩)

/-- `MAX-2SAT` belongs to `MAX SNP`. -/
def max2SAT_inMaxSNP : InMaxSNP max2SAT := ⟨max2satSig, max2satForm, 1, 1, max2SAT_lReduces_to_maxSNP0⟩

/-- `MAX SNP₀` signature for `MAX-CUT`: binary edge `E(u, v)`, unary partition `S`, 2 vars. -/
def maxCutSig : MaxSNPSig := ⟨[2], [1], 2⟩

/-- Quantifier-free formula defining `MAX-CUT` inside `MAX SNP₀`. -/
def maxCutForm : QFForm maxCutSig :=
  .and (.inAtom 0 [⟨0, by decide⟩, ⟨1, by decide⟩])
    (.or (.and (.exAtom 0 [⟨0, by decide⟩]) (.not (.exAtom 0 [⟨1, by decide⟩])))
         (.and (.not (.exAtom 0 [⟨0, by decide⟩])) (.exAtom 0 [⟨1, by decide⟩])))

/-- Canonical `MAX SNP₀` version of `MAX-CUT`. -/
def maxCutMaxSNP0 : MaxOptProblem := maxSNP0Problem maxCutSig maxCutForm

private def cutToStruct (G : GraphInst) : RelStruct maxCutSig where
  univSize := G.val.numVerts
  inputTables := [makeBinaryTable G.val.numVerts fun u v => decide ((u, v) ∈ G.val.edges)]
  tables_len := rfl
  tables_wf i := by
    rcases i with ⟨k, hk⟩; cases k with
    | zero => simp [maxCutSig, makeBinaryTable_length, Nat.pow_two]
    | succ _ => simp [maxCutSig] at hk

private def cutToStructPoly : PolyTime codecGraphInst (relStructCodec maxCutSig) cutToStruct :=
  let hn := polyTime_comp multiGraphNumVertsPoly (polyTime_subtypeVal _ _)
  let hle : ∀ G : GraphInst, G.val.numVerts ≤ (codecGraphInst.encode G).size := fun G => by
    have h1 := codecUnaryNat_size G.val.numVerts
    simp only [codecGraphInst, codecSubtype, codecMultiGraphInst, codecUnaryNatList, Val.size] at *; omega
  let hedges := polyTime_comp multiGraphEdgesPoly
    (polyTime_comp (polyTime_subtypeVal _ _) (polyTime_fst (polyTime_id _)))
  let hmem0 := polyTime_listMem
    (polyTime_snd (polyTime_id (codecProd codecGraphInst (codecProd codecNat codecNat)))) hedges
  let hmem : PolyTime (codecProd codecGraphInst (codecProd codecNat codecNat)) codecBool
      (fun q => decide ((q.2.1, q.2.2) ∈ q.1.val.edges)) :=
    ⟨hmem0.prog, fun q => by
      rw [hmem0.spec q]; congr 1; exact Bool.eq_iff_iff.mpr (by simp)⟩
  polyTime_relStruct cutToStruct (fun _ => rfl) (fun _ => rfl) hn hle
    (polyTime_listCons (polyTime_makeBinaryTable hn hle hmem)
      (polyTime_const _ (codecList (codecList codecBool)) []))

private theorem cutToStruct_count_eq (G : GraphInst) (S : List Bool) :
    maxSNP0Val maxCutSig maxCutForm (cutToStruct G) S = maxCut.val G S := by
  set n := G.val.numVerts; have hnd : G.val.edges.Nodup := decide_eq_true_eq.mp G.property
  dsimp only [maxSNP0Val, maxCut, restrictProblem, maxCutMulti]
  have hu : (cutToStruct G).univSize = n := rfl
  have htabs : (cutToStruct G).inputTables = [makeBinaryTable n (fun u v => decide ((u, v) ∈ G.val.edges))] := rfl
  have ho : existOffset maxCutSig 0 n = 0 := by simp [existOffset, maxCutSig]
  have hev : ∀ u v : Nat, u < n → v < n →
      maxCutForm.eval (cutToStruct G) S [u, v] =
        (decide ((u, v) ∈ G.val.edges) && (S.getD u false != S.getD v false)) := fun u v hcu hcv => by
    simp only [maxCutForm, qfform_and, qfform_or, qfform_not, qfform_in2, qfform_ex1, List.getD_cons_zero,
      List.getD_cons_succ, hu, htabs, ho, Nat.zero_add, makeBinaryTable_getD _ hcu hcv]
    cases S.getD u false <;> cases S.getD v false <;> simp
  refine countP_nodup_range_bij hnd (n ^ maxCutSig.foArity) _ _
    (fun e => tupleIndex n [e.1, e.2]) (fun t => (t % n, (t / n) % n)) ?_ ?_
  · intro e he; have hwf := G.val.edges_wf e he
    have hu1 : e.1 < n := lt_trans hwf.1 hwf.2; have hv1 : e.2 < n := hwf.2
    have hxs : ∀ w ∈ [e.1, e.2], w < n := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> assumption
    have hmod : tupleIndex n [e.1, e.2] % n = e.1 := by
      simp only [tupleIndex, Nat.mul_zero, Nat.add_zero]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu1]
    have hdiv : (tupleIndex n [e.1, e.2] / n) % n = e.2 := by
      have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hu1
      simp only [tupleIndex, Nat.mul_zero, Nat.add_zero]
      rw [Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt hu1, Nat.zero_add, Nat.mod_eq_of_lt hv1]
    have htup : tupleOfIndex n maxCutSig.foArity (tupleIndex n [e.1, e.2]) = [e.1, e.2] := by
      simpa [maxCutSig] using tupleOfIndex_tupleIndex n [e.1, e.2] hxs
    refine ⟨by simpa [maxCutSig, hu] using tupleIndex_lt_pow n [e.1, e.2] hxs, Prod.ext hmod hdiv, ?_⟩
    rw [hu, htup, hev e.1 e.2 hu1 hv1, decide_eq_true_eq.mpr he, Bool.true_and]
  · intro t ht hpt; rw [hu] at hpt
    have hn_pos : 0 < n := by rcases Nat.eq_zero_or_pos n with hn0 | hn0 <;> [simp [hn0, maxCutSig] at ht; exact hn0]
    have hlt := tupleOfIndex_lt hn_pos maxCutSig.foArity t
    have htup : tupleOfIndex n maxCutSig.foArity t = [t % n, (t / n) % n] := rfl
    rw [htup, hev _ _ (hlt (t % n) (by simp [htup])) (hlt ((t / n) % n) (by simp [htup])),
      Bool.and_eq_true, decide_eq_true_eq] at hpt
    have hback := tupleIndex_tupleOfIndex n maxCutSig.foArity t ht; rw [htup] at hback; exact ⟨hpt.1, hback⟩

/-- Explicit `(1, 1)` `L`-reduction from `MAX-CUT` to `maxCutMaxSNP0`. -/
def maxCut_lReduces_to_maxSNP0 : LReduction maxCut maxCutMaxSNP0 1 1 :=
  lReduction_unit_of_equiv cutToStruct cutToStructPoly (fun _ (S : List Bool) => S)
    (polyTime_snd (polyTime_id _)) (fun _ S => S)
    (fun G S hS => ⟨by simp [maxCut, restrictProblem, maxCutMulti]; simpa [maxCutMaxSNP0, maxSNP0Problem,
        totalSBits, maxCutSig, cutToStruct] using hS,
      by simpa [maxCutMaxSNP0, maxSNP0Problem] using cutToStruct_count_eq G S⟩)
    (fun G S hS => ⟨by dsimp only [maxCutMaxSNP0, maxSNP0Problem]; simp [totalSBits, maxCutSig, cutToStruct]
                       simpa [maxCut, restrictProblem, maxCutMulti] using hS,
      by simpa [maxCutMaxSNP0, maxSNP0Problem] using (cutToStruct_count_eq G S).symm⟩)

/-- `MAX-CUT` belongs to `MAX SNP`. -/
def maxCut_inMaxSNP : InMaxSNP maxCut := ⟨maxCutSig, maxCutForm, 1, 1, maxCut_lReduces_to_maxSNP0⟩

/-- `MAX SNP₀` signature for bounded-degree independent set `MAX-IS-B`. -/
def maxISBSig (B : Nat) : MaxSNPSig := ⟨List.replicate B 2 ++ List.replicate B 1, [1], B + 1⟩

private def conjList {sig : MaxSNPSig} : List (QFForm sig) → QFForm sig
  | [] => .const true | f :: fs => .and f (conjList fs)

private theorem qfform_conjList {sig : MaxSNPSig} (G : RelStruct sig) (S : List Bool) (xs : List Nat)
    (fs : List (QFForm sig)) : (conjList fs).eval G S xs = fs.all fun f => f.eval G S xs := by
  induction fs with | nil => rfl | cons _ _ ih => simp [conjList, QFForm.eval, ih]

/-- Quantifier-free formula defining `MAX-IS-B` inside `MAX SNP₀`. -/
def maxISBForm (B : Nat) : QFForm (maxISBSig B) :=
  let v0 : Fin (maxISBSig B).foArity := ⟨0, Nat.zero_lt_succ B⟩
  let adjFs := (List.finRange B).map fun k => .inAtom k.val [v0, ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩]
  let indFs := (List.finRange B).map fun k =>
    .or (.not (.inAtom (B + k.val) [v0])) (.not (.exAtom 0 [⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩]))
  .and (conjList adjFs) (.and (.exAtom 0 [v0]) (conjList indFs))

/-- Canonical `MAX SNP₀` version of `MAX-IS-B`. -/
def maxISBMaxSNP0 (B : Nat) : MaxOptProblem := maxSNP0Problem (maxISBSig B) (maxISBForm B)

private theorem graphNbrs_eq_filter_map (es : List (Nat × Nat)) (v : Nat) :
    graphNbrs es v = (es.filter fun e => decide (e.1 = v) || decide (e.2 = v)).map
      fun e => if e.1 = v then e.2 else e.1 := by
  induction es with
  | nil => simp [graphNbrs]
  | cons e es ih =>
      simp only [graphNbrs, List.filterMap_cons, List.filter_cons] at ih ⊢
      by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v <;> simp [h1, h2] <;> exact ih

private theorem graphNbrs_mem_iff {es : List (Nat × Nat)} {n v w : Nat}
    (hwf : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : w ∈ graphNbrs es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  rw [graphNbrs_eq_filter_map, List.mem_map]; constructor
  · rintro ⟨⟨a, b⟩, hm, rfl⟩; simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hm
    by_cases ha : a = v
    · simp only [ha, ↓reduceIte]; left; simpa [ha] using hm.1
    · have hb : b = v := by simpa [ha] using hm.2
      simp only [ha, ↓reduceIte]; right; simpa [hb] using hm.1
  · rintro (h | h)
    · exact ⟨(v, w), List.mem_filter.mpr ⟨h, by simp⟩, by simp⟩
    · have hne : w ≠ v := Nat.ne_of_lt (hwf (w, v) h).1
      exact ⟨(w, v), List.mem_filter.mpr ⟨h, by simp⟩, by simp [hne]⟩

private def isbNbrSlot (G : MultiGraphInst) (k v : Nat) : Nat :=
  let nbrs := graphNbrs G.edges v; if k < nbrs.length then nbrs.getD k 0 else v

private theorem isbNbrSlot_lt {G : MultiGraphInst} {k v : Nat} (hv : v < G.numVerts) :
    isbNbrSlot G k v < G.numVerts := by
  dsimp only [isbNbrSlot]; split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; simp only [Option.getD_some]
    rcases (graphNbrs_mem_iff G.edges_wf).mp (List.getElem_mem h) with he | he
    · exact (G.edges_wf _ he).2
    · exact lt_trans (G.edges_wf _ he).1 (G.edges_wf _ he).2
  · exact hv

private theorem list_getD_append_map_range {α : Type} (d : α) (B k : Nat) (f g : Nat → α) :
    ((List.range B).map f ++ (List.range B).map g).getD k d =
      if k < B then f k else if k < B + B then g (k - B) else d := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h1 : k < B
  · rw [List.getElem?_append_left (by simp [h1]), List.getElem?_map, List.getElem?_range h1]; simp [h1]
  · by_cases h2 : k < B + B
    · have hk2 : k - B < B := by omega
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_map,
        List.length_map, List.length_range, List.getElem?_range hk2]; simp [h1, h2]
    · rw [List.getElem?_eq_none (by simp; omega)]; simp [h1, h2]

private def isbToStruct (B : Nat) (G : BoundedDegGraphInst B) : RelStruct (maxISBSig B) where
  univSize := G.val.val.numVerts
  inputTables :=
    (List.range B).map (fun k =>
      makeBinaryTable G.val.val.numVerts fun v w => decide (w = isbNbrSlot G.val.val k v)) ++
    (List.range B).map (fun k =>
      makeUnaryTable G.val.val.numVerts fun v => decide (k < (graphNbrs G.val.val.edges v).length))
  tables_len := by simp [maxISBSig]
  tables_wf i := by
    have hR : (maxISBSig B).inputArities[i] = (maxISBSig B).inputArities.getD i.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]; rfl
    have hk' : i.val < B + B := by simpa [maxISBSig] using i.isLt
    rw [hR, list_getD_append_map_range]; dsimp only [maxISBSig]
    by_cases hkb : i.val < B
    · simp [hkb, List.getD_eq_getElem?_getD, List.getElem?_append_left, makeBinaryTable_length, Nat.pow_two]
    · have hle : B ≤ i.val := Nat.le_of_not_lt hkb
      have hkB : i.val - B < B := by omega
      simp only [hkb, ↓reduceIte, hk', makeUnaryTable_length]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; exact hle)]; simp [hkB]

private def graphNbrsPoly (B : Nat) :
    PolyTime (codecProd (codecBoundedDegGraphInst B) codecNat) (codecList codecNat)
      (fun q => graphNbrs q.1.val.val.edges q.2) :=
  let cIn := codecProd (codecBoundedDegGraphInst B) codecNat
  let hmg : PolyTime cIn codecMultiGraphInst (fun q => q.1.val.val) :=
    polyTime_comp (polyTime_subtypeVal _ _)
      (polyTime_comp (polyTime_subtypeVal _ _) (polyTime_fst (polyTime_id _)))
  let hv := polyTime_comp (polyTime_snd (polyTime_id cIn)) (polyTime_fst (polyTime_id _))
  let he1 := polyTime_fst (polyTime_snd (polyTime_id (codecProd cIn (codecProd codecNat codecNat))))
  let he2 := polyTime_snd (polyTime_snd (polyTime_id (codecProd cIn (codecProd codecNat codecNat))))
  let hp : PolyTime (codecProd cIn (codecProd codecNat codecNat)) codecBool
      (fun r => decide (r.2.1 = r.1.2) || decide (r.2.2 = r.1.2)) :=
    polyTime_boolOr (polyTime_eq he1 hv) (polyTime_eq he2 hv)
  let hbody : PolyTime (codecProd cIn (codecProd codecNat codecNat)) codecNat
      (fun r => if r.2.1 = r.1.2 then r.2.2 else r.2.1) :=
    let h := polyTime_ite (polyTime_eq he1 hv) he2 he1
    ⟨h.prog, fun r => by simpa [decide_eq_true_eq] using h.spec r⟩
  let h := polyTime_listMap (polyTime_listFilter (polyTime_comp multiGraphEdgesPoly hmg) hp) hbody
  ⟨h.prog, fun q => by rw [graphNbrs_eq_filter_map]; exact h.spec q⟩

private def isbToStructPoly (B : Nat) :
    PolyTime (codecBoundedDegGraphInst B) (relStructCodec (maxISBSig B)) (isbToStruct B) :=
  let hmg : PolyTime (codecBoundedDegGraphInst B) codecMultiGraphInst (fun G => G.val.val) :=
    polyTime_comp (polyTime_subtypeVal _ _) (polyTime_subtypeVal _ _)
  let hn := polyTime_comp multiGraphNumVertsPoly hmg
  let hle : ∀ G : BoundedDegGraphInst B, G.val.val.numVerts ≤ ((codecBoundedDegGraphInst B).encode G).size :=
    fun G => by
      have := codecUnaryNat_size G.val.val.numVerts
      simp only [codecBoundedDegGraphInst, codecGraphInst, codecSubtype, codecMultiGraphInst,
        codecUnaryNatList, Val.size] at *
      omega
  let mkBin (k : Nat) :=
    let cP := codecProd (codecBoundedDegGraphInst B) (codecProd codecNat codecNat)
    let hv := polyTime_fst (polyTime_snd (polyTime_id cP))
    let hw := polyTime_snd (polyTime_snd (polyTime_id cP))
    let hnb := polyTime_comp (graphNbrsPoly B) (polyTime_pair (polyTime_fst (polyTime_id _)) hv)
    let hslot := polyTime_ite (polyTime_natLt (polyTime_const _ codecNat k) (polyTime_listLen hnb))
      (polyTime_listGetD 0 hnb (polyTime_const _ codecNat k)) hv
    let heq : PolyTime cP codecBool (fun q => decide (q.2.2 = isbNbrSlot q.1.val.val k q.2.1)) :=
      let h0 := polyTime_eq hw hslot
      ⟨h0.prog, fun q => by simpa [isbNbrSlot, decide_eq_true_eq] using h0.spec q⟩
    polyTime_makeBinaryTable hn hle heq
  let mkUn (k : Nat) :=
    polyTime_makeUnaryTable hn hle
      (polyTime_natLt (polyTime_const _ codecNat k) (polyTime_listLen (graphNbrsPoly B)))
  polyTime_relStruct (isbToStruct B) (fun _ => rfl) (fun _ => rfl) hn hle
    (polyTime_listAppend (polyTime_listConstMap _ mkBin B) (polyTime_listConstMap _ mkUn B))

private def isbRepair (G : MultiGraphInst) (S : List Bool) : List Bool :=
  (List.range G.numVerts).map fun v =>
    S.getD v false && (graphNbrs G.edges v).all fun w => !(S.getD w false)

private def isbRepairPoly (B : Nat) :
    PolyTime (codecProd (codecBoundedDegGraphInst B) (codecList codecBool)) (codecList codecBool)
      (fun p => isbRepair p.1.val.val p.2) :=
  let cEnv := codecProd (codecBoundedDegGraphInst B) (codecList codecBool)
  let hmg := polyTime_comp (polyTime_subtypeVal _ _)
    (polyTime_comp (polyTime_subtypeVal _ _) (polyTime_fst (polyTime_id cEnv)))
  let hn := polyTime_comp multiGraphNumVertsPoly hmg
  let hle : ∀ p : BoundedDegGraphInst B × List Bool,
      p.1.val.val.numVerts ≤ 1 * ((cEnv.encode p).size + 1) ^ 1 := fun p => by
    have := codecUnaryNat_size p.1.val.val.numVerts
    simp only [cEnv, codecProd, codecBoundedDegGraphInst, codecGraphInst, codecSubtype,
      codecMultiGraphInst, codecUnaryNatList, Val.size, Nat.one_mul, Nat.pow_one] at *
    omega
  let cIn := codecProd cEnv codecNat
  let hSv := polyTime_listGetD false
    (polyTime_comp (polyTime_snd (polyTime_id cEnv)) (polyTime_fst (polyTime_id cIn)))
    (polyTime_snd (polyTime_id cIn))
  let hnb := polyTime_comp (graphNbrsPoly B) (polyTime_pair
    (polyTime_comp (polyTime_fst (polyTime_id cEnv)) (polyTime_fst (polyTime_id cIn)))
    (polyTime_snd (polyTime_id cIn)))
  let hp_all : PolyTime (codecProd cIn codecNat) codecBool (fun r => !(r.1.1.2.getD r.2 false)) :=
    polyTime_boolNot (polyTime_listGetD false
      (polyTime_comp (polyTime_snd (polyTime_id cEnv))
        (polyTime_comp (polyTime_fst (polyTime_id cIn)) (polyTime_fst (polyTime_id _))))
      (polyTime_snd (polyTime_id _)))
  polyTime_listMap (polyTime_rangeBounded 1 1 hn hle)
    (polyTime_boolAnd hSv (polyTime_listAll hnb hp_all))

private theorem isbRepair_valid {G : MultiGraphInst} (S : List Bool) :
    (isbRepair G S).length = G.numVerts ∧ isIndSetBool G.edges (isbRepair G S) = true := by
  refine ⟨by simp [isbRepair], ?_⟩
  simp only [isIndSetBool, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  intro e he; have hw := G.edges_wf e he
  have hrep : ∀ v, v < G.numVerts → (isbRepair G S).getD v false =
      (S.getD v false && (graphNbrs G.edges v).all fun w => !(S.getD w false)) := fun v hv => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [isbRepair]; exact hv)]
    simp [isbRepair]
  rw [hrep e.1 (lt_trans hw.1 hw.2), hrep e.2 hw.2]
  by_cases hb : (S.getD e.1 false && (graphNbrs G.edges e.1).all fun w => !(S.getD w false)) = false
  · exact Or.inl hb
  · right; have h1t := Bool.eq_true_of_not_eq_false hb
    rw [Bool.and_eq_true, List.all_eq_true] at h1t
    have hS2 : S.getD e.2 false = false := by
      simpa using h1t.2 e.2 ((graphNbrs_mem_iff G.edges_wf).mpr (Or.inl he))
    rw [hS2, Bool.false_and]

private theorem isbToStruct_count_eq (B : Nat) (G : BoundedDegGraphInst B) (S : List Bool) :
    maxSNP0Val (maxISBSig B) (maxISBForm B) (isbToStruct B G) S =
      (isbRepair G.val.val S).countP (fun b => b) := by
  set n := G.val.val.numVerts
  rw [show (isbRepair G.val.val S).countP (fun b => b) = (List.range n).countP
      (fun v => S.getD v false && (graphNbrs G.val.val.edges v).all fun w => !(S.getD w false)) by
    dsimp only [n]; simp [isbRepair, List.countP_map, Function.comp_def]]
  dsimp only [maxSNP0Val]
  have hu : (isbToStruct B G).univSize = n := rfl
  have ho : existOffset (maxISBSig B) 0 n = 0 := by simp [existOffset, maxISBSig]
  have hev : ∀ (v : Nat) (ws : List Nat), v < n → ws.length = B → (∀ w ∈ ws, w < n) →
      (maxISBForm B).eval (isbToStruct B G) S (v :: ws) =
        ((List.finRange B).all (fun k => decide (ws.getD k.val 0 = isbNbrSlot G.val.val k.val v)) &&
          (S.getD v false && (List.finRange B).all fun k =>
            !decide (k.val < (graphNbrs G.val.val.edges v).length) || !S.getD (ws.getD k.val 0) false)) := by
    intro v ws hv hlen hws
    have hv' : v < G.val.val.numVerts := hv
    have hw_lt' : ∀ k : Fin B, ws.getD k.val 0 < G.val.val.numVerts := fun k => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hws _ (List.getElem_mem _)
    have h1 : ∀ k : Fin B, QFForm.eval (isbToStruct B G) S (v :: ws)
        (.inAtom k.val [⟨0, Nat.zero_lt_succ B⟩, ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩]) =
        decide (ws.getD k.val 0 = isbNbrSlot G.val.val k.val v) := fun k => by
      simp only [qfform_in2, List.getD_cons_zero, List.getD_cons_succ, isbToStruct,
        list_getD_append_map_range, k.isLt, ↓reduceIte, makeBinaryTable_getD _ hv' (hw_lt' k)]
    have h2 : ∀ k : Fin B, QFForm.eval (isbToStruct B G) S (v :: ws)
        (.or (.not (.inAtom (B + k.val) [⟨0, Nat.zero_lt_succ B⟩]))
          (.not (.exAtom 0 [⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩]))) =
        (!decide (k.val < (graphNbrs G.val.val.edges v).length) || !S.getD (ws.getD k.val 0) false) := fun k => by
      have hnb : ¬(B + k.val < B) := by omega
      have hnb2 : B + k.val < B + B := by omega
      simp only [qfform_or, qfform_not, qfform_in1, qfform_ex1, List.getD_cons_zero, List.getD_cons_succ,
        hu, ho, Nat.zero_add]
      simp only [isbToStruct, list_getD_append_map_range, hnb, ↓reduceIte, hnb2, Nat.add_sub_cancel_left]
      rw [makeUnaryTable_getD _ hv']
    simp only [maxISBForm, qfform_and, qfform_conjList, qfform_ex1, List.all_map, Function.comp_def,
      List.getD_cons_zero, hu, ho, Nat.zero_add, h1, h2]
  let idxFn := fun v : Nat => tupleIndex n (v :: (List.finRange B).map fun k => isbNbrSlot G.val.val k.val v)
  refine countP_range_bij idxFn (fun t => t % n) ?_ ?_
  · intro v hv
    let ws := (List.finRange B).map fun k => isbNbrSlot G.val.val k.val v
    have hxs : ∀ u ∈ v :: ws, u < n := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hv
      · rcases List.mem_map.mp hmem with ⟨k, _, rfl⟩; exact isbNbrSlot_lt hv
    have hdeg : (graphNbrs G.val.val.edges v).length ≤ B := by
      rw [graphNbrs_eq_filter_map, List.length_map]
      have hg := G.property; simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hg; exact hg v hv
    have hk_get : ∀ k : Fin B, ws.getD k.val 0 = isbNbrSlot G.val.val k.val v := fun k => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [ws, k.isLt])]; simp [ws]
    refine ⟨by simpa [idxFn, ws, maxISBSig, hu] using tupleIndex_lt_pow n (v :: ws) hxs,
      by simp only [idxFn, tupleIndex]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv], ?_⟩
    have htup : tupleOfIndex n (maxISBSig B).foArity (idxFn v) = v :: ws := by
      simpa [idxFn, ws, maxISBSig] using tupleOfIndex_tupleIndex n (v :: ws) hxs
    rw [hu, htup, hev v ws hv (by simp [ws]) (fun w hw => hxs w (List.mem_cons_of_mem v hw))]
    have hall1 : (List.finRange B).all (fun k => decide (ws.getD k.val 0 = isbNbrSlot G.val.val k.val v)) = true := by
      simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq]; exact fun k _ => hk_get k
    have hall2 : (List.finRange B).all (fun k =>
        !decide (k.val < (graphNbrs G.val.val.edges v).length) || !S.getD (ws.getD k.val 0) false) =
        (graphNbrs G.val.val.edges v).all (fun w => !S.getD w false) := by
      rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt, hk_get]
      constructor
      · intro h w hw; rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
        rcases h ⟨k, lt_of_lt_of_le hk hdeg⟩ trivial with hge | hns
        · exact absurd hk (Nat.not_lt.mpr hge)
        · simpa [isbNbrSlot, hk] using hns
      · intro h k _; by_cases hk : k.val < (graphNbrs G.val.val.edges v).length
        · right; simpa [isbNbrSlot, hk] using h _ (List.getElem_mem hk)
        · exact Or.inl (Nat.le_of_not_lt hk)
    rw [hall1, Bool.true_and, hall2]
  · intro t ht hpt; rw [hu] at ht hpt
    have hn_pos : 0 < n := by rcases Nat.eq_zero_or_pos n with hn0 | hn0 <;> [simp [hn0, maxISBSig] at ht; exact hn0]
    have hlt := tupleOfIndex_lt hn_pos (maxISBSig B).foArity t
    have hlen : (tupleOfIndex n B (t / n)).length = B := tupleOfIndex_length n B (t / n)
    have htup : tupleOfIndex n (maxISBSig B).foArity t = (t % n) :: tupleOfIndex n B (t / n) := rfl
    have hv : t % n < n := hlt _ (by simp [htup])
    rw [htup, hev (t % n) _ hv hlen (fun w hw => hlt w (by simp [htup, hw])), Bool.and_eq_true,
      List.all_eq_true] at hpt
    have heq_ws : tupleOfIndex n B (t / n) = (List.finRange B).map fun k => isbNbrSlot G.val.val k.val (t % n) := by
      refine List.ext_getElem (by simp [hlen]) fun k hk1 _ => ?_
      have ha := hpt.1 ⟨k, by omega⟩ (List.mem_finRange _)
      simp only [decide_eq_true_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1] at ha; simpa using ha
    have hback := tupleIndex_tupleOfIndex n (maxISBSig B).foArity t ht
    rw [htup, heq_ws] at hback; exact ⟨hv, hback⟩

/-- Explicit `(1, 1)` `L`-reduction from `MAX-IS-B` to `maxISBMaxSNP0 B`. -/
def maxISB_lReduces_to_maxSNP0 (B : Nat) : LReduction (maxISB B) (maxISBMaxSNP0 B) 1 1 :=
  lReduction_unit_of_equiv (isbToStruct B) (isbToStructPoly B)
    (fun G S => isbRepair G.val.val S) (isbRepairPoly B) (fun _ I => I)
    (fun G S _ => by
      let G' : BoundedDegGraphInst B := G; let S' : List Bool := S
      have ⟨hl, hi⟩ := isbRepair_valid (G := G'.val.val) S'
      exact ⟨by simp only [maxISB, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hl, hi⟩,
        by simpa [maxISBMaxSNP0, maxSNP0Problem, maxISB] using isbToStruct_count_eq B G' S'⟩)
    (fun G I hI => by
      let G' : BoundedDegGraphInst B := G; let I' : List Bool := I
      have hI' : (decide (I'.length = G'.val.val.numVerts) && isIndSetBool G'.val.val.edges I') = true := hI
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hI'
      have heq_rep : isbRepair G'.val.val I' = I' := by
        refine List.ext_getElem (by simp [isbRepair, hI'.1]) fun v hv1 hv2 => ?_
        simp only [isbRepair, List.getElem_map, List.getElem_range]
        have hget : I'.getD v false = I'[v] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv2]; rfl
        rw [hget]; cases hIv : I'[v]
        · rfl
        · simp only [Bool.true_and, List.all_eq_true, Bool.not_eq_true']; intro w hw
          have hind : ∀ e ∈ G'.val.val.edges, !(I'.getD e.1 false && I'.getD e.2 false) = true := by
            simpa [isIndSetBool] using hI'.2
          rcases (graphNbrs_mem_iff G'.val.val.edges_wf).mp hw with he | he <;>
            (have hbw := hind _ he
             cases hIw : I'.getD w false <;> simp only [hget, hIv, hIw] at hbw ⊢
             exact absurd hbw (by decide))
      exact ⟨by dsimp only [maxISBMaxSNP0, maxSNP0Problem]; simp [totalSBits, maxISBSig, isbToStruct]; exact hI'.1,
        by simpa [maxISBMaxSNP0, maxSNP0Problem, maxISB, heq_rep] using (isbToStruct_count_eq B G' I').symm⟩)

/-- `MAX-IS-B` belongs to `MAX SNP` for every degree bound `B`. -/
def maxISB_inMaxSNP (B : Nat) : InMaxSNP (maxISB B) :=
  ⟨maxISBSig B, maxISBForm B, 1, 1, maxISB_lReduces_to_maxSNP0 B⟩

end PNP.PY91
