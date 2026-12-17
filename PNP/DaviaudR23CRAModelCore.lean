/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RS59FiniteAutomataCore
import PNP.LombardyS22WeightedCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Cost Register Automata Model and Ordered Peak Semifields (Daviaud & Ryzhikov 2023)

This module formalizes Section 2 and the algebraic ordered-semifield foundation of Section 4 of
Laure Daviaud and Andrew Ryzhikov, *"Universality and Forall-Exactness of Cost Register Automata
with Few Registers"*, *MFCS 2023*, LIPIcs Vol. 272, Article 40, pp. 40:1–40:15
(`doi:10.4230/LIPIcs.MFCS.2023.40`).

## Main Components

1. **Semirings and Ordered Peak Semifields (`CRASemiring`, `OrderedPeakSemifield`):**
   - Algebraic interface capturing commutative distributive ordered semifields `(K, ⊕, ⊗, ≼)`
     whose nonzero elements form a multiplicative group, equipped with a linear `1`-peak map
     `φ(x, y) = (c ⊗ x) ⊕ (d ⊗ y)`, an infinite-order unit `α`, and a reject sentinel `f ≺ 1`.
   - Proves the left-scaling identity `u ⊗ φ(x, y) = φ(u ⊗ x, u ⊗ y)` and integer-power laws
     for `α^k` (`k : ℤ`) uniformly over all instances.
2. **Concrete Semifield Instances (`MinPlusInt`, `NNRat`, `LexMinPlusInt`):**
   - Integer min-plus `(ℤ ∪ {+∞}, min, +, ≤)` with `α = 1`, `φ = min`, `f = -1`.
   - Non-negative rational plus-times `(ℚ_{≥0}, +, ×, ≥)` with `α = 2`, `φ(c, d) = (c + d) / 2`,
     and sentinel `f = 2 > 1` (proving `1`-peak via the pure-rational AM-GM identity
     `d(d + e - 2) = (d - 1)² + (de - 1) ≥ 0`, with zero use of real numbers).
   - Non-Archimedean lexicographic min-plus `((ℤ × ℤ) ∪ {+∞}, min, +, ≤_lex)` with `α = (0, 1)`.
3. **Copyless Linear CRAs with Resets (`CopylessLinearCRA`, Definition 1):**
   - Enforces strict single-use RHS copylessness (`IsCopyless`) on every transition.
   - Bridges directly to `PNP.RS59FiniteAutomataCore.RS59DFA` (underlying DFA projection) and
     `PNP.LombardyS22.KAutomaton` (exact `(Q × Fin (k + 1))`-state weighted automaton simulation).
4. **Example 2 (Figure 1, 2-Register Min-Plus CRA):**
   - Formalizes the 2-register copyless min-plus CRA of Example 2 and proves its exact semantics.
-/

set_option autoImplicit false

namespace PNP.DaviaudR23

open PNP.RS59FiniteAutomataCore
open PNP.LombardyS22

/-! ## Section 1: Semirings and Ordered Peak Semifields -/

/-- A semiring `(K, ⊕, ⊗)` with additive identity `zero` and multiplicative identity `one`. -/
structure CRASemiring (K : Type) where
  -- Additive identity `0`.
  zero : K
  -- Multiplicative identity `1`.
  one : K
  -- Semiring addition `⊕`.
  add : K → K → K
  -- Semiring multiplication `⊗`.
  mul : K → K → K
  -- Associativity of `⊕`.
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  -- Commutativity of `⊕`.
  add_comm : ∀ a b, add a b = add b a
  -- Left additive identity.
  zero_add : ∀ a, add zero a = a
  -- Right additive identity.
  add_zero : ∀ a, add a zero = a
  -- Associativity of `⊗`.
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  -- Left multiplicative identity.
  one_mul : ∀ a, mul one a = a
  -- Right multiplicative identity.
  mul_one : ∀ a, mul a one = a
  -- Left multiplicative absorption by `0`.
  zero_mul : ∀ a, mul zero a = zero
  -- Right multiplicative absorption by `0`.
  mul_zero : ∀ a, mul a zero = zero
  -- Left distributivity of `⊗` over `⊕`.
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  -- Right distributivity of `⊗` over `⊕`.
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Every Mathlib `Semiring` yields a `CRASemiring`. -/
def CRASemiring.ofMathlibSemiring (K : Type) [Semiring K] : CRASemiring K where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  zero_add := _root_.zero_add
  add_zero := _root_.add_zero
  mul_assoc := _root_.mul_assoc
  one_mul := _root_.one_mul
  mul_one := _root_.mul_one
  zero_mul := fun a => by simp
  mul_zero := fun a => by simp
  left_distrib := _root_.left_distrib
  right_distrib := _root_.right_distrib

/-- Natural-number power `d^n` in a `CRASemiring`. -/
def CRASemiring.npow {K : Type} (S : CRASemiring K) (d : K) : ℕ → K
  | 0 => S.one
  | n + 1 => S.mul (CRASemiring.npow S d n) d

/-- `CRASemiring.npow S d 0 = S.one`. -/
@[simp] theorem CRASemiring.npow_zero {K : Type} (S : CRASemiring K) (d : K) :
    S.npow d 0 = S.one := rfl

/-- `CRASemiring.npow S d (n + 1) = S.mul (S.npow d n) d`. -/
@[simp] theorem CRASemiring.npow_succ {K : Type} (S : CRASemiring K) (d : K) (n : ℕ) :
    S.npow d (n + 1) = S.mul (S.npow d n) d := rfl

/-- `CRASemiring.npow S d 1 = d`. -/
@[simp] theorem CRASemiring.npow_one {K : Type} (S : CRASemiring K) (d : K) :
    S.npow d 1 = d := S.one_mul d

/-- Additive exponent law `d^(m + n) = d^m ⊗ d^n` in any `CRASemiring`. -/
theorem CRASemiring.npow_add {K : Type} (S : CRASemiring K) (d : K) (m n : ℕ) :
    S.npow d (m + n) = S.mul (S.npow d m) (S.npow d n) := by
  induction n with
  | zero => simp [S.mul_one]
  | succ n ih => rw [Nat.add_succ, npow_succ, ih, npow_succ, S.mul_assoc]

/-- Recursive finite sum `⨁_{j : Fin k} f j` over a `CRASemiring`. -/
def finSum {K : Type} (S : CRASemiring K) : ∀ {k : ℕ}, (Fin k → K) → K
  | 0, _ => S.zero
  | _ + 1, f => S.add (f 0) (finSum S (fun i => f i.succ))

/-- Empty `finSum` equals `S.zero`. -/
@[simp] theorem finSum_zero {K : Type} (S : CRASemiring K) (f : Fin 0 → K) :
    finSum S f = S.zero := rfl

/-- Recursive unfolding of `finSum` at `k + 1`. -/
@[simp] theorem finSum_succ {K : Type} (S : CRASemiring K) {k : ℕ} (f : Fin (k + 1) → K) :
    finSum S f = S.add (f 0) (finSum S (fun i => f i.succ)) := rfl

/-- Explicit `finSum` formula for `k = 2`. -/
theorem finSum_two {K : Type} (S : CRASemiring K) (f : Fin 2 → K) :
    finSum S f = S.add (f 0) (f 1) := by
  simp [finSum, S.add_zero]

/-- Explicit `finSum` formula for `k = 3`. -/
theorem finSum_three {K : Type} (S : CRASemiring K) (f : Fin 3 → K) :
    finSum S f = S.add (f 0) (S.add (f 1) (f 2)) := by
  simp [finSum, S.add_zero]

/-- `finSum` over a Mathlib `Semiring` matches `Finset.univ.sum`. -/
theorem finSum_ofMathlibSemiring_eq_sum {K : Type} [Semiring K] {k : ℕ} (f : Fin k → K) :
    finSum (CRASemiring.ofMathlibSemiring K) f = ∑ j : Fin k, f j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (fun i => f i.succ))

/-- An ordered commutative distributive semifield `(K, ⊕, ⊗, ≼)` with multiplicative group on
`K \ {0}`, a `1`-peak linear map `φ(x, y) = (phiC ⊗ x) ⊕ (phiD ⊗ y)`, an infinite-order unit
`α`, and a reject sentinel `rejectVal ≺ 1`. -/
structure OrderedPeakSemifield (K : Type) extends CRASemiring K where
  -- Commutativity of `⊗`.
  mul_comm : ∀ a b, mul a b = mul b a
  -- Linear order `≼` on `K`.
  le : K → K → Prop
  -- Reflexivity of `≼`.
  le_refl : ∀ a, le a a
  -- Antisymmetry of `≼`.
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  -- Transitivity of `≼`.
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  -- Totality of `≼`.
  le_total : ∀ a b, le a b ∨ le b a
  -- Order compatibility of left multiplication.
  mul_le_mul_left : ∀ c {a b}, le a b → le (mul c a) (mul c b)
  -- Multiplicative inverse on `K \ {0}`.
  inv : K → K
  -- Non-degeneracy `1 ≠ 0`.
  one_ne_zero : one ≠ zero
  -- Closure of nonzero elements under `⊗`.
  mul_ne_zero : ∀ {a b}, a ≠ zero → b ≠ zero → mul a b ≠ zero
  -- Closure of nonzero elements under `inv`.
  inv_ne_zero : ∀ {a}, a ≠ zero → inv a ≠ zero
  -- Multiplicative inverse cancellation on `K \ {0}`.
  mul_inv_cancel : ∀ {a}, a ≠ zero → mul a (inv a) = one
  -- Designated unit `α` of infinite multiplicative order.
  alpha : K
  -- `α` belongs to the multiplicative group `K \ {0}`.
  alpha_ne_zero : alpha ≠ zero
  -- First coefficient `c` of the linear `1`-peak `φ(x, y) = (c ⊗ x) ⊕ (d ⊗ y)`.
  phiC : K
  -- Second coefficient `d` of the linear `1`-peak `φ(x, y) = (c ⊗ x) ⊕ (d ⊗ y)`.
  phiD : K
  -- `1`-peak property of `φ`: whenever `d ⊗ e ≼ 1`, we have `φ(d, e) ≼ 1` and
  -- `φ(d, e) = 1 ↔ d = 1 ∧ e = 1`.
  phi_one_peak : ∀ d e, le (mul d e) one →
    le (add (mul phiC d) (mul phiD e)) one ∧
    (add (mul phiC d) (mul phiD e) = one ↔ d = one ∧ e = one)
  -- Reject sentinel `f` strictly below `1`.
  rejectVal : K
  -- `rejectVal ≼ 1`.
  rejectVal_le_one : le rejectVal one
  -- `rejectVal ≠ 1`.
  rejectVal_ne_one : rejectVal ≠ one
  -- Infinite order of `α`: `α^n ≠ 1` for every `n > 0`.
  alpha_npow_ne_one : ∀ n : ℕ, 0 < n → toCRASemiring.npow alpha n ≠ one

namespace OrderedPeakSemifield

variable {K : Type} (F : OrderedPeakSemifield K)

/-- Strict order `a ≺ b` associated to `F.le`. -/
def lt (a b : K) : Prop := F.le a b ∧ a ≠ b

/-- The designated linear `1`-peak transformation `φ(x, y) = (phiC ⊗ x) ⊕ (phiD ⊗ y)`. -/
def phi (x y : K) : K := F.add (F.mul F.phiC x) (F.mul F.phiD y)

/-- Integer power `d^k` in `F` for `k : ℤ`. -/
def zpow (d : K) : ℤ → K
  | Int.ofNat n => F.toCRASemiring.npow d n
  | Int.negSucc n => F.inv (F.toCRASemiring.npow d (n + 1))

/-- Left inverse cancellation `a⁻¹ ⊗ a = 1` for nonzero `a`. -/
theorem inv_mul_cancel {a : K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel ha]

/-- `a ≺ b` implies `a ≼ b`. -/
theorem le_of_lt {a b : K} (h : F.lt a b) : F.le a b := h.1

/-- `rejectVal ≺ 1`. -/
theorem rejectVal_lt_one : F.lt F.rejectVal F.one :=
  ⟨F.rejectVal_le_one, F.rejectVal_ne_one⟩

/-- Transitivity `a ≺ b → b ≼ c → a ≺ c`. -/
theorem lt_of_lt_of_le {a b c : K} (hab : F.lt a b) (hbc : F.le b c) : F.lt a c :=
  ⟨F.le_trans hab.1 hbc, fun hac => hab.2 (F.le_antisymm hab.1 (hac ▸ hbc))⟩

/-- Transitivity `a ≼ b → b ≺ c → a ≺ c`. -/
theorem lt_of_le_of_lt {a b c : K} (hab : F.le a b) (hbc : F.lt b c) : F.lt a c :=
  ⟨F.le_trans hab hbc.1, fun hac => hbc.2 (F.le_antisymm hbc.1 (hac ▸ hab))⟩

/-- Left-scaling distributivity of `⊗` over `φ`: `u ⊗ φ(x, y) = φ(u ⊗ x, u ⊗ y)`. -/
theorem phi_mul_left (u x y : K) :
    F.mul u (F.phi x y) = F.phi (F.mul u x) (F.mul u y) := by
  unfold phi
  rw [F.left_distrib]
  have h1 : F.mul u (F.mul F.phiC x) = F.mul F.phiC (F.mul u x) := by
    rw [← F.mul_assoc, F.mul_comm u F.phiC, F.mul_assoc]
  have h2 : F.mul u (F.mul F.phiD y) = F.mul F.phiD (F.mul u y) := by
    rw [← F.mul_assoc, F.mul_comm u F.phiD, F.mul_assoc]
  rw [h1, h2]

/-- `1`-peak upper bound: if `d ⊗ e ≼ 1`, then `φ(d, e) ≼ 1`. -/
theorem phi_le_one {d e : K} (h : F.le (F.mul d e) F.one) : F.le (F.phi d e) F.one :=
  (F.phi_one_peak d e h).1

/-- `1`-peak equality characterization: if `d ⊗ e ≼ 1`, then `φ(d, e) = 1 ↔ d = 1 ∧ e = 1`. -/
theorem phi_eq_one_iff {d e : K} (h : F.le (F.mul d e) F.one) :
    F.phi d e = F.one ↔ d = F.one ∧ e = F.one :=
  (F.phi_one_peak d e h).2

/-- `1`-peak strict inequality: if `d ⊗ e ≼ 1` and `d ≠ 1 ∨ e ≠ 1`, then `φ(d, e) ≺ 1`. -/
theorem phi_lt_one_of_ne {d e : K} (h : F.le (F.mul d e) F.one)
    (hne : d ≠ F.one ∨ e ≠ F.one) : F.lt (F.phi d e) F.one := by
  refine ⟨F.phi_le_one h, fun heq => ?_⟩
  obtain ⟨hd, he⟩ := (F.phi_eq_one_iff h).mp heq
  rcases hne with h1 | h2
  · exact h1 hd
  · exact h2 he

/-- Nonzero elements have nonzero natural powers. -/
theorem npow_ne_zero {d : K} (hd : d ≠ F.zero) (n : ℕ) :
    F.toCRASemiring.npow d n ≠ F.zero := by
  induction n with
  | zero => exact F.one_ne_zero
  | succ n ih => exact F.mul_ne_zero ih hd

/-- Uniqueness of multiplicative inverse on `K \ {0}`. -/
theorem inv_unique {a b : K} (ha : a ≠ F.zero) (hab : F.mul a b = F.one) : b = F.inv a := by
  calc b = F.mul F.one b := (F.one_mul b).symm
    _ = F.mul (F.mul (F.inv a) a) b := by rw [F.inv_mul_cancel ha]
    _ = F.mul (F.inv a) (F.mul a b) := F.mul_assoc _ _ _
    _ = F.mul (F.inv a) F.one := by rw [hab]
    _ = F.inv a := F.mul_one _

/-- Inverse of `1` is `1`. -/
theorem inv_one : F.inv F.one = F.one :=
  (F.inv_unique F.one_ne_zero (F.one_mul F.one)).symm

/-- Inverse of a product `(a ⊗ b)⁻¹ = a⁻¹ ⊗ b⁻¹`. -/
theorem inv_mul {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  symm
  apply F.inv_unique (F.mul_ne_zero ha hb)
  calc F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b))
      = F.mul (F.mul a (F.inv a)) (F.mul b (F.inv b)) := by
        rw [F.mul_assoc, ← F.mul_assoc b, F.mul_comm b (F.inv a),
            F.mul_assoc (F.inv a), ← F.mul_assoc a]
    _ = F.mul F.one F.one := by rw [F.mul_inv_cancel ha, F.mul_inv_cancel hb]
    _ = F.one := F.one_mul _

/-- Double inverse `(a⁻¹)⁻¹ = a`. -/
theorem inv_inv {a : K} (ha : a ≠ F.zero) : F.inv (F.inv a) = a :=
  (F.inv_unique (F.inv_ne_zero ha) (F.inv_mul_cancel ha)).symm

/-- `zpow d 0 = 1`. -/
@[simp] theorem zpow_zero (d : K) : F.zpow d 0 = F.one := rfl

/-- `zpow d 1 = d`. -/
@[simp] theorem zpow_one (d : K) : F.zpow d 1 = d := F.one_mul d

/-- `zpow d (n : ℤ) = npow d n`. -/
@[simp] theorem zpow_ofNat (d : K) (n : ℕ) : F.zpow d (n : ℤ) = F.toCRASemiring.npow d n := rfl

/-- Nonzero elements have nonzero integer powers. -/
theorem zpow_ne_zero {d : K} (hd : d ≠ F.zero) (k : ℤ) : F.zpow d k ≠ F.zero := by
  cases k with
  | ofNat n => exact F.npow_ne_zero hd n
  | negSucc n => exact F.inv_ne_zero (F.npow_ne_zero hd (n + 1))

/-- Negation law for integer powers `d^(-k) = (d^k)⁻¹`. -/
theorem zpow_neg {d : K} (hd : d ≠ F.zero) (k : ℤ) : F.zpow d (-k) = F.inv (F.zpow d k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact F.inv_one.symm
    | succ n => rfl
  | negSucc n =>
    change F.toCRASemiring.npow d (n + 1) = F.inv (F.inv (F.toCRASemiring.npow d (n + 1)))
    exact (F.inv_inv (F.npow_ne_zero hd (n + 1))).symm

/-- Subtraction law `d^m ⊗ (d^n)⁻¹ = d^(m - n)` for natural `m, n`. -/
theorem npow_mul_inv_npow {d : K} (hd : d ≠ F.zero) (m n : ℕ) :
    F.mul (F.toCRASemiring.npow d m) (F.inv (F.toCRASemiring.npow d n)) =
      F.zpow d ((m : ℤ) - (n : ℤ)) := by
  rcases le_or_gt n m with hle | hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hsub : ((n + k : ℕ) : ℤ) - (n : ℤ) = (k : ℤ) := by omega
    rw [hsub, zpow_ofNat, F.toCRASemiring.npow_add, F.mul_comm (F.toCRASemiring.npow d n),
        F.mul_assoc, F.mul_inv_cancel (F.npow_ne_zero hd n), F.mul_one]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt
    have hsub : (m : ℤ) - ((m + 1 + k : ℕ) : ℤ) = Int.negSucc k := by omega
    have hnat : m + 1 + k = m + (k + 1) := by omega
    rw [hsub, hnat]
    change F.mul (F.toCRASemiring.npow d m) (F.inv (F.toCRASemiring.npow d (m + (k + 1)))) =
      F.inv (F.toCRASemiring.npow d (k + 1))
    rw [F.toCRASemiring.npow_add,
        F.inv_mul (F.npow_ne_zero hd m) (F.npow_ne_zero hd (k + 1)),
        ← F.mul_assoc, F.mul_inv_cancel (F.npow_ne_zero hd m), F.one_mul]

/-- Additive law for integer powers `d^(a + b) = d^a ⊗ d^b`. -/
theorem zpow_add {d : K} (hd : d ≠ F.zero) (a b : ℤ) :
    F.zpow d (a + b) = F.mul (F.zpow d a) (F.zpow d b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact F.toCRASemiring.npow_add d m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : ℤ) - ((n + 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [h, ← F.npow_mul_inv_npow hd m (n + 1)]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : ℤ) - ((m + 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [h, ← F.npow_mul_inv_npow hd n (m + 1), F.mul_comm]
      rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      have hnat : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h]
      change F.inv (F.toCRASemiring.npow d (m + n + 1 + 1)) =
        F.mul (F.inv (F.toCRASemiring.npow d (m + 1))) (F.inv (F.toCRASemiring.npow d (n + 1)))
      rw [hnat, F.toCRASemiring.npow_add,
          F.inv_mul (F.npow_ne_zero hd (m + 1)) (F.npow_ne_zero hd (n + 1))]

/-- Iterated multiplication by `d^c` for `n` steps equals `d^(c * n)`. -/
theorem zpow_mul_nat {d : K} (hd : d ≠ F.zero) (c : ℤ) (n : ℕ) :
    F.toCRASemiring.npow (F.zpow d c) n = F.zpow d (c * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [CRASemiring.npow_succ, ih, ← F.zpow_add hd]
    congr 1; push_cast; ring

/-- Infinite order of `α`: `α^k = 1 → k = 0` for all `k : ℤ`. -/
theorem alpha_inf_order (k : ℤ) (hk : F.zpow F.alpha k = F.one) : k = 0 := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact absurd hk (F.alpha_npow_ne_one (n + 1) (Nat.succ_pos n))
  | negSucc n =>
    exfalso
    have hinv : F.toCRASemiring.npow F.alpha (n + 1) = F.one := by
      have h1 := congrArg F.inv hk
      change F.inv (F.inv (F.toCRASemiring.npow F.alpha (n + 1))) = F.inv F.one at h1
      rw [F.inv_inv (F.npow_ne_zero F.alpha_ne_zero (n + 1)), F.inv_one] at h1
      exact h1
    exact F.alpha_npow_ne_one (n + 1) (Nat.succ_pos n) hinv

/-- Injectivity of `k ↦ α^k` on `ℤ`. -/
theorem zpow_alpha_inj {m n : ℤ} (h : F.zpow F.alpha m = F.zpow F.alpha n) : m = n := by
  have hdiff : F.zpow F.alpha (m - n) = F.one := by
    rw [sub_eq_add_neg, F.zpow_add F.alpha_ne_zero, F.zpow_neg F.alpha_ne_zero, h,
        F.mul_inv_cancel (F.zpow_ne_zero F.alpha_ne_zero n)]
  have h0 := F.alpha_inf_order (m - n) hdiff
  omega

end OrderedPeakSemifield

/-! ## Section 2: Concrete Ordered Peak Semifields -/

/-- Elements of the integer tropical (min-plus) semiring `ℤ ∪ {+∞}`. -/
inductive MinPlusInt : Type where
  -- A finite integer weight.
  | finite (z : ℤ)
  -- The additive identity `+∞`.
  | top
  deriving DecidableEq, Repr

namespace MinPlusInt

/-- Addition (`min`) in the integer min-plus semiring. -/
def add : MinPlusInt → MinPlusInt → MinPlusInt
  | .top, x => x
  | x, .top => x
  | .finite a, .finite b => .finite (min a b)

/-- Multiplication (`+`) in the integer min-plus semiring. -/
def mul : MinPlusInt → MinPlusInt → MinPlusInt
  | .top, _ => .top
  | _, .top => .top
  | .finite a, .finite b => .finite (a + b)

/-- Multiplicative inverse (integer negation) in `ℤ ∪ {+∞}`. -/
def inv : MinPlusInt → MinPlusInt
  | .top => .top
  | .finite a => .finite (-a)

/-- Linear order `≤` on `ℤ ∪ {+∞}` with `+∞` as top element. -/
def le : MinPlusInt → MinPlusInt → Prop
  | _, .top => True
  | .top, .finite _ => False
  | .finite a, .finite b => a ≤ b

/-- Strict order `<` on `ℤ ∪ {+∞}`. -/
def lt (a b : MinPlusInt) : Prop := le a b ∧ a ≠ b

/-- Decidable `le` on `MinPlusInt`. -/
instance decidableLe (a b : MinPlusInt) : Decidable (le a b) := by
  cases a <;> cases b <;> unfold le <;> infer_instance

/-- Decidable `lt` on `MinPlusInt`. -/
instance decidableLt (a b : MinPlusInt) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (le a b ∧ a ≠ b))

/-- Underlying `CRASemiring` of `(ℤ ∪ {+∞}, min, +)`. -/
def minPlusSemiring : CRASemiring MinPlusInt where
  zero := .top
  one := .finite 0
  add := add
  mul := mul
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [add, min_assoc]
  add_comm a b := by cases a <;> cases b <;> simp [add, min_comm]
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [mul, _root_.add_assoc]
  one_mul a := by cases a <;> simp [mul]
  mul_one a := by cases a <;> simp [mul]
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> simp [add, mul, min_add_add_left]
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> simp [add, mul, min_add_add_right]

/-- `minPlusSemiring.npow (.finite 1) n = .finite n`. -/
theorem minPlus_npow_one (n : ℕ) :
    minPlusSemiring.npow (.finite 1) n = .finite (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CRASemiring.npow_succ, ih]
    change mul (.finite (n : ℤ)) (.finite 1) = .finite ((n + 1 : ℕ) : ℤ)
    simp [mul]

/-- Ordered peak semifield `(ℤ ∪ {+∞}, min, +, ≤)` with `α = 1`, `φ = min`, `f = -1`. -/
def minPlusSemifield : OrderedPeakSemifield MinPlusInt :=
  { minPlusSemiring with
    mul_comm := fun a b => by cases a <;> cases b <;> simp [minPlusSemiring, mul, _root_.add_comm]
    le := le
    le_refl := fun a => by cases a <;> simp [le]
    le_antisymm := fun {a b} hab hba => by
      cases a <;> cases b <;> simp [le] at hab hba ⊢; omega
    le_trans := fun {a b c} hab hbc => by
      cases a <;> cases b <;> cases c <;> simp [le] at hab hbc ⊢; omega
    le_total := fun a b => by cases a <;> cases b <;> simp [le]; omega
    mul_le_mul_left := fun c {a b} hab => by
      cases c <;> cases a <;> cases b <;> simp [minPlusSemiring, le, mul] at hab ⊢; omega
    inv := inv
    one_ne_zero := by decide
    mul_ne_zero := fun {a b} ha hb => by
      cases a <;> cases b <;> simp [minPlusSemiring, mul] at ha hb ⊢
    inv_ne_zero := fun {a} ha => by cases a <;> simp [minPlusSemiring, inv] at ha ⊢
    mul_inv_cancel := fun {a} ha => by
      cases a with
      | top => exact absurd rfl ha
      | finite z => simp [minPlusSemiring, mul, inv]
    alpha := .finite 1
    alpha_ne_zero := by decide
    phiC := .finite 0
    phiD := .finite 0
    phi_one_peak := fun d e hde => by
      cases d with
      | top => cases e <;> simp [minPlusSemiring, mul, le] at hde
      | finite a =>
        cases e with
        | top => simp [minPlusSemiring, mul, le] at hde
        | finite b =>
          simp [minPlusSemiring, mul, add, le] at hde ⊢
          exact ⟨by omega, ⟨fun h => by omega, fun h => by omega⟩⟩
    rejectVal := .finite (-1)
    rejectVal_le_one := by simp [minPlusSemiring, le]
    rejectVal_ne_one := by decide
    alpha_npow_ne_one := fun n hn h => by
      rw [minPlus_npow_one] at h
      injection h with h'
      omega }

/-- Explicit formula `minPlusSemifield.zpow (.finite 1) k = .finite k`. -/
theorem minPlus_zpow_alpha (k : ℤ) :
    minPlusSemifield.zpow (.finite 1) k = .finite k := by
  cases k with
  | ofNat n => exact minPlus_npow_one n
  | negSucc n =>
    change inv (minPlusSemiring.npow (.finite 1) (n + 1)) = .finite (Int.negSucc n)
    rw [minPlus_npow_one (n + 1)]
    simp [inv]; omega

/-- `minPlusSemifield.lt a (.finite 0)` holds iff `a` is a strictly negative finite integer. -/
theorem minPlus_lt_zero_iff (a : MinPlusInt) :
    minPlusSemifield.lt a (.finite 0) ↔ ∃ z : ℤ, a = .finite z ∧ z < 0 := by
  cases a with
  | top =>
    change (le .top (.finite 0) ∧ MinPlusInt.top ≠ .finite 0) ↔ _
    simp [le]
  | finite z =>
    change (le (.finite z) (.finite 0) ∧ MinPlusInt.finite z ≠ .finite 0) ↔ _
    simp only [le, ne_eq, finite.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨z, rfl, by omega⟩
    · rintro ⟨w, h1, h2⟩; subst h1; exact ⟨by omega, by omega⟩

end MinPlusInt

/-- Non-negative rational numbers `ℚ_{≥0}` (purely rational, no real numbers). -/
structure NNRat : Type where
  -- Underlying rational value.
  val : ℚ
  -- Non-negativity witness `0 ≤ val`.
  nonneg : 0 ≤ val
  deriving DecidableEq

/-- Extensionality for `NNRat`. -/
@[ext] theorem NNRat.ext {a b : NNRat} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

namespace NNRat

/-- Zero in `ℚ_{≥0}`. -/
def zero : NNRat := ⟨0, le_refl 0⟩

/-- One in `ℚ_{≥0}`. -/
def one : NNRat := ⟨1, by norm_num⟩

/-- Two in `ℚ_{≥0}` (used both as `α = 2` and reject sentinel `f = 2 > 1`). -/
def two : NNRat := ⟨2, by norm_num⟩

/-- One-half `1/2` in `ℚ_{≥0}`. -/
def half : NNRat := ⟨(1 : ℚ) / 2, by norm_num⟩

/-- Addition in `ℚ_{≥0}`. -/
def add (a b : NNRat) : NNRat := ⟨a.val + b.val, add_nonneg a.nonneg b.nonneg⟩

/-- Multiplication in `ℚ_{≥0}`. -/
def mul (a b : NNRat) : NNRat := ⟨a.val * b.val, mul_nonneg a.nonneg b.nonneg⟩

/-- Multiplicative inverse in `ℚ_{≥0}`. -/
def inv (a : NNRat) : NNRat := ⟨a.val⁻¹, inv_nonneg.mpr a.nonneg⟩

/-- Reversed order `a ≼ b ↔ b ≤ a` on `ℚ_{≥0}`, so `a ≼ 1 ↔ a ≥ 1` and `a ≺ 1 ↔ a > 1`. -/
def revLe (a b : NNRat) : Prop := b.val ≤ a.val

/-- Purely rational AM-GM `1`-peak identity:
if `d, e ≥ 0` and `d * e ≥ 1`, then `(d + e) / 2 ≥ 1`, with equality iff `d = 1 ∧ e = 1`. -/
theorem rat_amgm_one_peak {d e : ℚ} (hd : 0 ≤ d) (he : 0 ≤ e) (hde : 1 ≤ d * e) :
    1 ≤ (d + e) / 2 ∧ ((d + e) / 2 = 1 ↔ d = 1 ∧ e = 1) := by
  have hd_pos : 0 < d := by
    rcases lt_or_eq_of_le hd with hlt | rfl
    · exact hlt
    · exfalso; linarith
  have hident : d * (d + e - 2) = (d - 1) ^ 2 + (d * e - 1) := by ring
  have hsq : 0 ≤ (d - 1) ^ 2 := sq_nonneg (d - 1)
  have hprod : 0 ≤ d * (d + e - 2) := by linarith
  have hsum : 0 ≤ d + e - 2 := by
    by_contra hlt
    have hlt' : d + e - 2 < 0 := lt_of_not_ge hlt
    have hneg : d * (d + e - 2) < 0 := mul_neg_of_pos_of_neg hd_pos hlt'
    linarith
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hde2 : d + e - 2 = 0 := by linarith
    have hzero : (d - 1) ^ 2 + (d * e - 1) = 0 := by rw [← hident, hde2, mul_zero]
    have hd1 : d - 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-- Underlying `CRASemiring` of `(ℚ_{≥0}, +, ×)`. -/
def plusTimesSemiring : CRASemiring NNRat where
  zero := zero
  one := one
  add := add
  mul := mul
  add_assoc a b c := NNRat.ext (_root_.add_assoc a.val b.val c.val)
  add_comm a b := NNRat.ext (_root_.add_comm a.val b.val)
  zero_add a := NNRat.ext (_root_.zero_add a.val)
  add_zero a := NNRat.ext (_root_.add_zero a.val)
  mul_assoc a b c := NNRat.ext (_root_.mul_assoc a.val b.val c.val)
  one_mul a := NNRat.ext (_root_.one_mul a.val)
  mul_one a := NNRat.ext (_root_.mul_one a.val)
  zero_mul a := NNRat.ext (by change (0 : ℚ) * a.val = 0; ring)
  mul_zero a := NNRat.ext (by change a.val * (0 : ℚ) = 0; ring)
  left_distrib a b c := NNRat.ext (_root_.left_distrib a.val b.val c.val)
  right_distrib a b c := NNRat.ext (_root_.right_distrib a.val b.val c.val)

/-- `2^n > 1` in `ℚ_{≥0}` for all `n > 0`. -/
theorem two_npow_gt_one (n : ℕ) (hn : 0 < n) :
    1 < (plusTimesSemiring.npow two n).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => change (1 : ℚ) < 1 * 2; norm_num
    | succ k =>
      have hk := ih (Nat.succ_pos k)
      change 1 < (plusTimesSemiring.npow two (k + 1)).val * 2
      linarith

/-- Ordered peak semifield `(ℚ_{≥0}, +, ×, ≥)` with `α = 2`, `φ(c, d) = (c + d)/2`, `f = 2`. -/
def plusTimesSemifield : OrderedPeakSemifield NNRat :=
  { plusTimesSemiring with
    mul_comm := fun a b => NNRat.ext (_root_.mul_comm a.val b.val)
    le := revLe
    le_refl := fun a => le_refl a.val
    le_antisymm := fun {a b} hab hba => NNRat.ext (le_antisymm hba hab)
    le_trans := fun {a b c} hab hbc => le_trans hbc hab
    le_total := fun a b => by
      rcases le_total b.val a.val with h | h
      · exact Or.inl h
      · exact Or.inr h
    mul_le_mul_left := fun c {a b} hab => mul_le_mul_of_nonneg_left hab c.nonneg
    inv := inv
    one_ne_zero := fun h => by
      have hv := congrArg NNRat.val h; norm_num [plusTimesSemiring, one, zero] at hv
    mul_ne_zero := fun {a b} ha hb h => by
      have hv := congrArg NNRat.val h
      rcases mul_eq_zero.mp hv with h1 | h2
      · exact ha (NNRat.ext h1)
      · exact hb (NNRat.ext h2)
    inv_ne_zero := fun {a} ha h => by
      have hv := congrArg NNRat.val h
      exact ha (NNRat.ext (inv_eq_zero.mp hv))
    mul_inv_cancel := fun {a} ha =>
      NNRat.ext (mul_inv_cancel₀ (fun h0 => ha (NNRat.ext h0)))
    alpha := two
    alpha_ne_zero := fun h => by
      have hv := congrArg NNRat.val h; norm_num [plusTimesSemiring, two, zero] at hv
    phiC := half
    phiD := half
    phi_one_peak := fun d e hde => by
      have hpeak := rat_amgm_one_peak d.nonneg e.nonneg hde
      have hval : (plusTimesSemiring.add (plusTimesSemiring.mul half d)
          (plusTimesSemiring.mul half e)).val = (d.val + e.val) / 2 := by
        change (1 : ℚ) / 2 * d.val + (1 : ℚ) / 2 * e.val = (d.val + e.val) / 2; ring
      refine ⟨by
        change (1 : ℚ) ≤ (plusTimesSemiring.add (plusTimesSemiring.mul half d)
          (plusTimesSemiring.mul half e)).val
        rw [hval]; exact hpeak.1, ?_⟩
      constructor
      · intro heq
        have hv : (d.val + e.val) / 2 = 1 := by rw [← hval]; exact congrArg NNRat.val heq
        obtain ⟨hd1, he1⟩ := hpeak.2.mp hv
        exact ⟨NNRat.ext hd1, NNRat.ext he1⟩
      · rintro ⟨rfl, rfl⟩
        apply NNRat.ext
        rw [hval]
        norm_num [plusTimesSemiring, one]
    rejectVal := two
    rejectVal_le_one := by change (1 : ℚ) ≤ 2; norm_num
    rejectVal_ne_one := fun h => by
      have hv := congrArg NNRat.val h; norm_num [plusTimesSemiring, two, one] at hv
    alpha_npow_ne_one := fun n hn h => by
      have hgt := two_npow_gt_one n hn
      have hv := congrArg NNRat.val h
      change (plusTimesSemiring.npow two n).val = 1 at hv
      linarith }

/-- In `(ℚ_{≥0}, +, ×, ≥)`, `a ≺ 1` holds iff `1 < a.val`. -/
theorem plusTimes_lt_one_iff (a : NNRat) :
    plusTimesSemifield.lt a one ↔ 1 < a.val := by
  constructor
  · rintro ⟨hle, hne⟩
    exact lt_of_le_of_ne hle (fun hv => hne (NNRat.ext hv.symm))
  · intro hlt
    exact ⟨le_of_lt hlt, fun heq => by have := congrArg NNRat.val heq; change a.val = 1 at this; linarith⟩

/-- Negative control: `0` is not a valid reject sentinel in `(ℚ_{≥0}, +, ×, ≥)` because
`0 < 1`, whereas `f = 2` satisfies `2 > 1`. -/
theorem plusTimes_zero_not_lt_one : ¬ plusTimesSemifield.lt zero one := by
  rw [plusTimes_lt_one_iff]; norm_num [zero]

end NNRat

/-- Non-Archimedean lexicographic integer min-plus semifield `(ℤ × ℤ) ∪ {+∞}`. -/
inductive LexMinPlusInt : Type where
  -- Finite pair `(a, b) ∈ ℤ × ℤ`.
  | finite (a b : ℤ)
  -- Top element `+∞`.
  | top
  deriving DecidableEq, Repr

namespace LexMinPlusInt

/-- Lexicographic order on `ℤ × ℤ` extended with `+∞` at the top. -/
def le : LexMinPlusInt → LexMinPlusInt → Prop
  | _, .top => True
  | .top, .finite _ _ => False
  | .finite a₁ b₁, .finite a₂ b₂ => a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ ≤ b₂)

/-- Decidable `le` on `LexMinPlusInt`. -/
instance decidableLe (x y : LexMinPlusInt) : Decidable (le x y) := by
  cases x <;> cases y <;> unfold le <;> infer_instance

/-- Lexicographic minimum `⊕` on `(ℤ × ℤ) ∪ {+∞}`. -/
def add (x y : LexMinPlusInt) : LexMinPlusInt := if le x y then x else y

/-- Componentwise addition `⊗` on `(ℤ × ℤ) ∪ {+∞}`. -/
def mul : LexMinPlusInt → LexMinPlusInt → LexMinPlusInt
  | .top, _ => .top
  | _, .top => .top
  | .finite a₁ b₁, .finite a₂ b₂ => .finite (a₁ + a₂) (b₁ + b₂)

/-- Componentwise negation (multiplicative inverse) on `(ℤ × ℤ) ∪ {+∞}`. -/
def inv : LexMinPlusInt → LexMinPlusInt
  | .top => .top
  | .finite a b => .finite (-a) (-b)

/-- Reflexivity of `LexMinPlusInt.le`. -/
theorem le_refl (x : LexMinPlusInt) : le x x := by cases x <;> simp [le]

/-- Antisymmetry of `LexMinPlusInt.le`. -/
theorem le_antisymm {x y : LexMinPlusInt} (hxy : le x y) (hyx : le y x) : x = y := by
  cases x <;> cases y <;> simp [le] at hxy hyx ⊢; omega

/-- Transitivity of `LexMinPlusInt.le`. -/
theorem le_trans {x y z : LexMinPlusInt} (hxy : le x y) (hyz : le y z) : le x z := by
  cases x <;> cases y <;> cases z <;> simp [le] at hxy hyz ⊢; omega

/-- Totality of `LexMinPlusInt.le`. -/
theorem le_total (x y : LexMinPlusInt) : le x y ∨ le y x := by
  cases x <;> cases y <;> simp [le]; omega

/-- Left multiplication preserves `LexMinPlusInt.le`. -/
theorem mul_le_mul_left (c : LexMinPlusInt) {x y : LexMinPlusInt} (hxy : le x y) :
    le (mul c x) (mul c y) := by
  cases c <;> cases x <;> cases y <;> simp [le, mul] at hxy ⊢; omega

/-- `add x y = x` when `le x y`. -/
theorem add_eq_left {x y : LexMinPlusInt} (h : le x y) : add x y = x := by
  unfold add; split
  · rfl
  · rename_i h'; exact absurd h h'

/-- `add x y = y` when `le y x`. -/
theorem add_eq_right {x y : LexMinPlusInt} (h : le y x) : add x y = y := by
  unfold add; split
  · rename_i hxy; exact le_antisymm hxy h
  · rfl

/-- Underlying `CRASemiring` of `LexMinPlusInt`. -/
def lexMinPlusSemiring : CRASemiring LexMinPlusInt where
  zero := .top
  one := .finite 0 0
  add := add
  mul := mul
  add_assoc a b c := by
    rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb
    · rw [add_eq_left hab, add_eq_left (le_trans hab hbc), add_eq_left hbc, add_eq_left hab]
    · rcases le_total a c with hac | hca
      · rw [add_eq_left hab, add_eq_left hac, add_eq_right hcb, add_eq_left hac]
      · rw [add_eq_left hab, add_eq_right hca, add_eq_right hcb, add_eq_right hca]
    · rw [add_eq_right hba, add_eq_left hbc, add_eq_right hba]
    · rw [add_eq_right hba, add_eq_right hcb, add_eq_right (le_trans hcb hba)]
  add_comm a b := by
    rcases le_total a b with hab | hba
    · rw [add_eq_left hab, add_eq_right hab]
    · rw [add_eq_right hba, add_eq_left hba]
  zero_add a := add_eq_right (by cases a <;> simp [le])
  add_zero a := add_eq_left (by cases a <;> simp [le])
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [mul, _root_.add_assoc]
  one_mul a := by cases a <;> simp [mul]
  mul_one a := by cases a <;> simp [mul]
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by
    rcases le_total b c with hbc | hcb
    · rw [add_eq_left hbc, add_eq_left (mul_le_mul_left a hbc)]
    · rw [add_eq_right hcb, add_eq_right (mul_le_mul_left a hcb)]
  right_distrib a b c := by
    have hcomm : ∀ x y, mul x y = mul y x := fun x y => by
      cases x <;> cases y <;> simp [mul, _root_.add_comm]
    rcases le_total a b with hab | hba
    · rw [add_eq_left hab, hcomm a c, hcomm b c, add_eq_left (mul_le_mul_left c hab), hcomm c a]
    · rw [add_eq_right hba, hcomm a c, hcomm b c, add_eq_right (mul_le_mul_left c hba), hcomm c b]

/-- `lexMinPlusSemiring.npow (.finite 0 1) n = .finite 0 n`. -/
theorem lex_npow_alpha (n : ℕ) :
    lexMinPlusSemiring.npow (.finite 0 1) n = .finite 0 (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CRASemiring.npow_succ, ih]
    change mul (.finite 0 (n : ℤ)) (.finite 0 1) = .finite 0 ((n + 1 : ℕ) : ℤ)
    simp [mul]

/-- Non-Archimedean ordered peak semifield over `((ℤ × ℤ) ∪ {+∞}, min, +, ≤_lex)` with
infinitesimal generator `α = (0, 1)`, `φ = min`, and `f = (-1, 0)`. -/
def lexMinPlusSemifield : OrderedPeakSemifield LexMinPlusInt :=
  { lexMinPlusSemiring with
    mul_comm := fun a b => by cases a <;> cases b <;> simp [lexMinPlusSemiring, mul, _root_.add_comm]
    le := le
    le_refl := le_refl
    le_antisymm := le_antisymm
    le_trans := le_trans
    le_total := le_total
    mul_le_mul_left := mul_le_mul_left
    inv := inv
    one_ne_zero := by decide
    mul_ne_zero := fun {a b} ha hb => by
      cases a <;> cases b <;> simp [lexMinPlusSemiring, mul] at ha hb ⊢
    inv_ne_zero := fun {a} ha => by cases a <;> simp [lexMinPlusSemiring, inv] at ha ⊢
    mul_inv_cancel := fun {a} ha => by
      cases a with
      | top => exact absurd rfl ha
      | finite x y => simp [lexMinPlusSemiring, mul, inv]
    alpha := .finite 0 1
    alpha_ne_zero := by decide
    phiC := .finite 0 0
    phiD := .finite 0 0
    phi_one_peak := fun d e hde => by
      have h1m : ∀ x, mul (.finite 0 0) x = x := fun x => by cases x <;> simp [mul]
      change le (add (mul (.finite 0 0) d) (mul (.finite 0 0) e)) (.finite 0 0) ∧
        (add (mul (.finite 0 0) d) (mul (.finite 0 0) e) = .finite 0 0 ↔
          d = .finite 0 0 ∧ e = .finite 0 0)
      change le (mul d e) (.finite 0 0) at hde
      rw [h1m d, h1m e]
      cases d with
      | top => cases e <;> simp [mul, le] at hde
      | finite a₁ b₁ =>
        cases e with
        | top => simp [mul, le] at hde
        | finite a₂ b₂ =>
          simp only [mul, le] at hde
          rcases le_total (.finite a₁ b₁) (.finite a₂ b₂) with h | h
          · rw [add_eq_left h]; simp only [le] at h ⊢
            refine ⟨by omega, ⟨fun heq => ?_, fun ⟨h1, _⟩ => h1⟩⟩
            injection heq with ha hb; subst ha; subst hb
            have ha2 : a₂ = 0 := by omega
            have hb2 : b₂ = 0 := by omega
            subst ha2; subst hb2; exact ⟨rfl, rfl⟩
          · rw [add_eq_right h]; simp only [le] at h ⊢
            refine ⟨by omega, ⟨fun heq => ?_, fun ⟨_, h2⟩ => h2⟩⟩
            injection heq with ha hb; subst ha; subst hb
            have ha1 : a₁ = 0 := by omega
            have hb1 : b₁ = 0 := by omega
            subst ha1; subst hb1; exact ⟨rfl, rfl⟩
    rejectVal := .finite (-1) 0
    rejectVal_le_one := by simp [lexMinPlusSemiring, le]
    rejectVal_ne_one := by decide
    alpha_npow_ne_one := fun n hn h => by
      rw [lex_npow_alpha] at h; injection h with _ h'; omega }

end LexMinPlusInt

/-! ## Section 3: Copyless Linear Cost Register Automata with Resets (Definition 1) -/

/-- A single register update in a linear CRA with resets (Definition 1):
either a linear combination `⨁_{j=1}^k m_j ⊗ r_j` or a constant reset `c`. -/
inductive RegUpdate (K : Type) (k : ℕ) : Type where
  -- Linear combination `⨁_j coeffs j ⊗ r_j`.
  | linear (coeffs : Fin k → K)
  -- Constant reset `r_i ← val`.
  | reset (val : K)

/-- Output function at a state of a linear CRA with resets (Definition 1):
either a linear combination of registers or a constant in `K`. -/
inductive OutputFn (K : Type) (k : ℕ) : Type where
  -- Linear combination `⨁_j coeffs j ⊗ r_j`.
  | linear (coeffs : Fin k → K)
  -- Constant output `val`.
  | const (val : K)

/-- Evaluate a single register update `u` on register valuation `σ : Fin k → K`. -/
def evalRegUpdate {K : Type} {k : ℕ} (S : CRASemiring K) (u : RegUpdate K k)
    (σ : Fin k → K) : K :=
  match u with
  | .linear coeffs => finSum S (fun j => S.mul (coeffs j) (σ j))
  | .reset val => val

/-- Evaluate an output function `o` on register valuation `σ : Fin k → K`. -/
def evalOutput {K : Type} {k : ℕ} (S : CRASemiring K) (o : OutputFn K k)
    (σ : Fin k → K) : K :=
  match o with
  | .linear coeffs => finSum S (fun j => S.mul (coeffs j) (σ j))
  | .const val => val

/-- Register `j` appears on the RHS of update `u` iff `u` is linear with nonzero coefficient `j`. -/
def RegUpdate.usesReg {K : Type} {k : ℕ} (S : CRASemiring K) (u : RegUpdate K k)
    (j : Fin k) : Prop :=
  match u with
  | .linear coeffs => coeffs j ≠ S.zero
  | .reset _ => False

/-- Strict single-use copylessness (Definition 1): every register `j` appears with nonzero
coefficient on the RHS of at most one target register `i`. -/
def IsCopyless {K : Type} {k : ℕ} (S : CRASemiring K) (upd : Fin k → RegUpdate K k) : Prop :=
  ∀ j i₁ i₂ : Fin k, (upd i₁).usesReg S j → (upd i₂).usesReg S j → i₁ = i₂

/-- Convenience builder for a scaled single-register update `r_i ← c ⊗ r_i`. -/
def RegUpdate.scale {K : Type} {k : ℕ} (S : CRASemiring K) (i : Fin k) (c : K) :
    RegUpdate K k :=
  .linear (fun j => if j = i then c else S.zero)

/-- Convenience builder for a 2-register linear combination `(c₁ ⊗ r_{i₁}) ⊕ (c₂ ⊗ r_{i₂})`. -/
def RegUpdate.comb2 {K : Type} {k : ℕ} (S : CRASemiring K)
    (i₁ i₂ : Fin k) (c₁ c₂ : K) : RegUpdate K k :=
  .linear (fun j => if j = i₁ then c₁ else if j = i₂ then c₂ else S.zero)

/-- `finSum` of a function identically equal to `S.zero` is `S.zero`. -/
theorem finSum_eq_zero {K : Type} (S : CRASemiring K) {k : ℕ} (f : Fin k → K)
    (hf : ∀ j, f j = S.zero) : finSum S f = S.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, hf 0, ih (fun j => f j.succ) (fun j => hf j.succ), S.zero_add]

/-- Evaluating `RegUpdate.scale S i c` on `σ` yields `c ⊗ σ i`. -/
theorem evalRegUpdate_scale {K : Type} {k : ℕ} (S : CRASemiring K) (i : Fin k)
    (c : K) (σ : Fin k → K) :
    evalRegUpdate S (RegUpdate.scale S i c) σ = S.mul c (σ i) := by
  dsimp only [evalRegUpdate, RegUpdate.scale]
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [finSum_succ]
    refine Fin.cases ?_ ?_ i
    · have hrest : finSum S (fun j : Fin k =>
          S.mul (if j.succ = (0 : Fin (k + 1)) then c else S.zero) (σ j.succ)) = S.zero :=
        finSum_eq_zero S _ (fun j => by simp [Fin.succ_ne_zero, S.zero_mul])
      simp only [↓reduceIte, hrest, S.add_zero]
    · intro i'
      have h0 : S.mul (if (0 : Fin (k + 1)) = i'.succ then c else S.zero) (σ 0) = S.zero := by
        have hne : (0 : Fin (k + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
        simp [hne, S.zero_mul]
      rw [h0, S.zero_add]
      have hstep : (fun j : Fin k =>
          S.mul (if j.succ = i'.succ then c else S.zero) (σ j.succ)) =
          (fun j : Fin k => S.mul (if j = i' then c else S.zero) (σ j.succ)) := by
        funext j
        by_cases hj : j = i'
        · subst hj; simp
        · have hne : j.succ ≠ i'.succ := fun heq => hj (Fin.succ_injective _ heq)
          simp [hj, hne]
      rw [hstep]; exact ih i' (fun j => σ j.succ)

/-- Diagonal scaled updates `r_i ← c_i ⊗ r_i` are always strictly copyless. -/
theorem isCopyless_diag {K : Type} {k : ℕ} (S : CRASemiring K) (c : Fin k → K) :
    IsCopyless S (fun i => RegUpdate.scale S i (c i)) := by
  intro j i₁ i₂ h1 h2
  simp only [RegUpdate.usesReg, RegUpdate.scale] at h1 h2
  have hj1 : j = i₁ := by by_contra hne; simp [hne] at h1
  have hj2 : j = i₂ := by by_contra hne; simp [hne] at h2
  exact hj1.symm.trans hj2

/-- A copyless linear cost register automaton with resets (Definition 1) having `k` registers
over semiring `(K, S)`, state space `Q`, and input alphabet `Alpha`. -/
structure CopylessLinearCRA {K : Type} (S : CRASemiring K) (Q Alpha : Type) (k : ℕ) where
  -- Unique initial state `s`.
  start : Q
  -- Underlying deterministic transition function `δ`.
  step : Q → Alpha → Q
  -- Initial register valuation `λ ∈ K^k`.
  initRegs : Fin k → K
  -- Per-transition register updates (linear combinations or constant resets).
  transUpd : Q → Alpha → Fin k → RegUpdate K k
  -- Strict copylessness witness on every transition `(q, a)`.
  copyless : ∀ q a, IsCopyless S (transUpd q a)
  -- Per-state output function (linear combination or constant).
  outFn : Q → OutputFn K k

namespace CopylessLinearCRA

variable {K Q Alpha : Type} {S : CRASemiring K} {k : ℕ}

/-- Single-step execution `(q, σ) --a--> (q', σ')`. -/
def runStep (A : CopylessLinearCRA S Q Alpha k) (q : Q) (σ : Fin k → K) (a : Alpha) :
    Q × (Fin k → K) :=
  (A.step q a, fun i => evalRegUpdate S (A.transUpd q a i) σ)

/-- Multi-step execution from state `q` and valuation `σ` along word `w`. -/
def runFrom (A : CopylessLinearCRA S Q Alpha k) :
    Q → (Fin k → K) → List Alpha → Q × (Fin k → K)
  | q, σ, [] => (q, σ)
  | q, σ, a :: w =>
    let next := A.runStep q σ a
    A.runFrom next.1 next.2 w

/-- Accepting run from `(A.start, A.initRegs)` along word `w`. -/
def run (A : CopylessLinearCRA S Q Alpha k) (w : List Alpha) : Q × (Fin k → K) :=
  A.runFrom A.start A.initRegs w

/-- Quantitative output `A(w) ∈ K` computed by `A` on word `w`. -/
def eval (A : CopylessLinearCRA S Q Alpha k) (w : List Alpha) : K :=
  let res := A.run w
  evalOutput S (A.outFn res.1) res.2

/-- Running on the empty word leaves `(q, σ)` unchanged. -/
@[simp] theorem runFrom_nil (A : CopylessLinearCRA S Q Alpha k) (q : Q) (σ : Fin k → K) :
    A.runFrom q σ [] = (q, σ) := rfl

/-- Running on `a :: w` takes one `runStep` and continues on `w`. -/
@[simp] theorem runFrom_cons (A : CopylessLinearCRA S Q Alpha k) (q : Q) (σ : Fin k → K)
    (a : Alpha) (w : List Alpha) :
    A.runFrom q σ (a :: w) = A.runFrom (A.runStep q σ a).1 (A.runStep q σ a).2 w := rfl

/-- Running on a concatenation `u ++ v` composes `runFrom`. -/
@[simp] theorem runFrom_append (A : CopylessLinearCRA S Q Alpha k) (q : Q) (σ : Fin k → K)
    (u v : List Alpha) :
    A.runFrom q σ (u ++ v) = A.runFrom (A.runFrom q σ u).1 (A.runFrom q σ u).2 v := by
  induction u generalizing q σ with
  | nil => rfl
  | cons a u ih => exact ih (A.runStep q σ a).1 (A.runStep q σ a).2

/-- Running from start on `u ++ v` continues from `A.run u`. -/
@[simp] theorem run_append (A : CopylessLinearCRA S Q Alpha k) (u v : List Alpha) :
    A.run (u ++ v) = A.runFrom (A.run u).1 (A.run u).2 v :=
  A.runFrom_append A.start A.initRegs u v

/-- Underlying `RS59DFA` obtained by forgetting register updates and supplying `accept`. -/
def toRS59DFA (A : CopylessLinearCRA S Q Alpha k) (accept : Q → Bool) : RS59DFA Q Alpha where
  start := A.start
  step := A.step
  accept := accept

/-- The state component of `A.runFrom q σ w` matches `RS59DFA.evalFrom` verbatim. -/
theorem runFrom_fst_eq_rs59DFA (A : CopylessLinearCRA S Q Alpha k) (accept : Q → Bool)
    (q : Q) (σ : Fin k → K) (w : List Alpha) :
    (A.runFrom q σ w).1 = (A.toRS59DFA accept).evalFrom q w := by
  induction w generalizing q σ with
  | nil => rfl
  | cons a w ih => exact ih (A.step q a) _

/-- Exact `(Q × Fin (k + 1))`-state `LombardyS22.KAutomaton` simulating any linear CRA with
resets over a commutative Mathlib semiring (Section 1: CRA → WA polynomial-time bridge). -/
def toKAutomaton [DecidableEq Q] [CommSemiring K]
    (A : CopylessLinearCRA (CRASemiring.ofMathlibSemiring K) Q Alpha k) :
    KAutomaton K Alpha (Q × Fin (k + 1)) where
  init p :=
    if p.1 = A.start then
      if h : p.2.val < k then A.initRegs ⟨p.2.val, h⟩ else 1
    else 0
  trans p a p' :=
    if p'.1 = A.step p.1 a then
      if hi : p'.2.val < k then
        match A.transUpd p.1 a ⟨p'.2.val, hi⟩ with
        | .linear coeffs => if hj : p.2.val < k then coeffs ⟨p.2.val, hj⟩ else 0
        | .reset val => if p.2.val = k then val else 0
      else
        if p.2.val = k then 1 else 0
    else 0
  final p :=
    match A.outFn p.1 with
    | .linear coeffs => if h : p.2.val < k then coeffs ⟨p.2.val, h⟩ else 0
    | .const val => if p.2.val = k then val else 0

/-- Homogeneous state-valuation encoding vector for `(q, σ)` in `Q × Fin (k + 1)`. -/
def stateVec [DecidableEq Q] [CommSemiring K] (q : Q) (σ : Fin k → K) :
    Q × Fin (k + 1) → K :=
  fun p =>
    if p.1 = q then
      if h : p.2.val < k then σ ⟨p.2.val, h⟩ else 1
    else 0

/-- One letter matrix step on `stateVec q σ` matches `A.runStep q σ a`. -/
theorem rowVecMul_toKAutomaton_letterMat [Fintype Q] [DecidableEq Q] [CommSemiring K]
    (A : CopylessLinearCRA (CRASemiring.ofMathlibSemiring K) Q Alpha k)
    (q : Q) (σ : Fin k → K) (a : Alpha) :
    rowVecMul (stateVec q σ) ((A.toKAutomaton).letterMat a) =
      stateVec (A.runStep q σ a).1 (A.runStep q σ a).2 := by
  funext ⟨q', i'⟩
  unfold rowVecMul KAutomaton.letterMat toKAutomaton stateVec runStep
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q (fun q₀ _ hne => by simp [hne])
    (fun h => absurd (Finset.mem_univ q) h)]
  simp only [↓reduceIte]
  by_cases hq' : q' = A.step q a
  · subst hq'
    simp only [↓reduceIte]
    by_cases hi : i'.val < k
    · simp only [hi, ↓reduceDIte]
      cases hupd : A.transUpd q a ⟨i'.val, hi⟩ with
      | linear coeffs =>
        rw [Fin.sum_univ_castSucc]
        have hlast : (if h : (Fin.last k).val < k then σ ⟨(Fin.last k).val, h⟩ else 1) *
            (if hj : (Fin.last k).val < k then coeffs ⟨(Fin.last k).val, hj⟩ else 0) = 0 := by
          simp
        rw [hlast, _root_.add_zero]
        dsimp only [evalRegUpdate]
        rw [finSum_ofMathlibSemiring_eq_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (Fin.castSucc j).val < k := j.isLt
        rw [dite_eq_left hj, dite_eq_left hj]
        exact _root_.mul_comm (σ j) (coeffs j)
      | reset val =>
        rw [Fin.sum_univ_castSucc]
        have hinit : (∑ j : Fin k,
            (if h : (Fin.castSucc j).val < k then σ ⟨(Fin.castSucc j).val, h⟩ else 1) *
            (if (Fin.castSucc j).val = k then val else 0)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [Nat.ne_of_lt j.isLt]
        rw [hinit, _root_.zero_add]; simp [evalRegUpdate]
    · simp only [hi, ↓reduceDIte]
      rw [Fin.sum_univ_castSucc]
      have hinit : (∑ j : Fin k,
          (if h : (Fin.castSucc j).val < k then σ ⟨(Fin.castSucc j).val, h⟩ else 1) *
          (if (Fin.castSucc j).val = k then (1 : K) else 0)) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [Nat.ne_of_lt j.isLt]
      rw [hinit, _root_.zero_add]; simp
  · simp [hq']

/-- Exact behavior equivalence between a linear CRA with resets and its `LombardyS22.KAutomaton`. -/
theorem toKAutomaton_behavior_eq [Fintype Q] [DecidableEq Q] [CommSemiring K]
    (A : CopylessLinearCRA (CRASemiring.ofMathlibSemiring K) Q Alpha k) (w : List Alpha) :
    (A.toKAutomaton).behavior w = A.eval w := by
  have hrow : ∀ (q : Q) (σ : Fin k → K) (u : List Alpha),
      rowVecMul (stateVec q σ) ((A.toKAutomaton).wordMat u) =
        stateVec (A.runFrom q σ u).1 (A.runFrom q σ u).2 := by
    intro q σ u
    induction u generalizing q σ with
    | nil =>
      rw [KAutomaton.wordMat_nil, runFrom_nil]
      funext p; unfold rowVecMul idMat
      rw [Finset.sum_eq_single p (fun b _ hbp => by simp [hbp])
        (fun h => absurd (Finset.mem_univ p) h)]
      simp
    | cons a u ih =>
      rw [KAutomaton.wordMat, ← rowVecMul_matMul, rowVecMul_toKAutomaton_letterMat]
      exact ih (A.runStep q σ a).1 (A.runStep q σ a).2
  unfold KAutomaton.behavior eval run
  have hinit : (A.toKAutomaton).init = stateVec A.start A.initRegs := rfl
  rw [← dotProd_rowVecMul, hinit, hrow A.start A.initRegs w]
  set res := A.runFrom A.start A.initRegs w
  unfold dotProd stateVec toKAutomaton
  dsimp only [evalOutput]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single res.1 (fun q₀ _ hne => by simp [hne])
    (fun h => absurd (Finset.mem_univ res.1) h)]
  simp only [↓reduceIte]
  cases hout : A.outFn res.1 with
  | linear coeffs =>
    dsimp only
    rw [Fin.sum_univ_castSucc]
    have hlast : (if h : (Fin.last k).val < k then res.2 ⟨(Fin.last k).val, h⟩ else 1) *
        (if h : (Fin.last k).val < k then coeffs ⟨(Fin.last k).val, h⟩ else 0) = 0 := by simp
    rw [hlast, _root_.add_zero, finSum_ofMathlibSemiring_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (Fin.castSucc j).val < k := j.isLt
    rw [dite_eq_left hj, dite_eq_left hj]
    exact _root_.mul_comm (res.2 j) (coeffs j)
  | const val =>
    dsimp only
    rw [Fin.sum_univ_castSucc]
    have hinit0 : (∑ j : Fin k,
        (if h : (Fin.castSucc j).val < k then res.2 ⟨(Fin.castSucc j).val, h⟩ else 1) *
        (if (Fin.castSucc j).val = k then val else 0)) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [Nat.ne_of_lt j.isLt]
    rw [hinit0, _root_.zero_add]; simp

end CopylessLinearCRA

/-! ## Section 4: Example 2 (Figure 1, 2-Register Min-Plus CRA) -/

/-- Two-letter alphabet `{a, ♯}` used in Example 2 and Section 3 (Proposition 5). -/
inductive BlockSym : Type where
  -- Letter `a`.
  | a
  -- Separator symbol `♯`.
  | hash
  deriving DecidableEq, Repr

/-- Register update `y ← min(x, y)` on 2 registers over `MinPlusInt`. -/
def ex2MinXY : RegUpdate MinPlusInt 2 :=
  .linear (fun _ => .finite 0)

/-- The 2-register copyless min-plus CRA of Example 2 (Figure 1, p. 40:4):
states `true` (`p`, initial) and `false` (`q`). -/
def example2CRA : CopylessLinearCRA MinPlusInt.minPlusSemiring Bool BlockSym 2 where
  start := true
  step _ s := match s with | .a => true | .hash => false
  initRegs _ := .finite 0
  transUpd _ s :=
    match s with
    | .a => fun i =>
        match i with
        | ⟨0, _⟩ => RegUpdate.scale MinPlusInt.minPlusSemiring 0 (.finite 1)
        | ⟨1, _⟩ => RegUpdate.scale MinPlusInt.minPlusSemiring 1 (.finite 0)
    | .hash => fun i =>
        match i with
        | ⟨0, _⟩ => .reset (.finite 0)
        | ⟨1, _⟩ => ex2MinXY
  copyless _ s := by
    cases s with
    | a =>
      intro j i₁ i₂ h1 h2
      fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
        simp [RegUpdate.usesReg, RegUpdate.scale, MinPlusInt.minPlusSemiring] at h1 h2 ⊢
    | hash =>
      intro j i₁ i₂ h1 h2
      fin_cases i₁ <;> fin_cases i₂ <;>
        simp [RegUpdate.usesReg, ex2MinXY] at h1 h2 ⊢
  outFn q :=
    if q then .linear (fun _ => .finite 0) else .const (.finite 0)

/-- Register state reached by `example2CRA` after reading a nonempty word `w` from `(x, y)`. -/
def ex2RunSpec : ℤ → ℤ → List BlockSym → Bool × ℤ × ℤ
  | x, y, [] => (true, x, y)
  | x, y, .a :: w =>
    match w with
    | [] => (true, x + 1, y)
    | _ => ex2RunSpec (x + 1) y w
  | x, y, .hash :: w =>
    match w with
    | [] => (false, 0, min x y)
    | _ => ex2RunSpec 0 (min x y) w

/-- Exact step-by-step evaluation lemma for `example2CRA`. -/
theorem example2CRA_runFrom (q : Bool) (x y : ℤ) (w : List BlockSym) :
    let res := example2CRA.runFrom q (fun i => if i = 0 then .finite x else .finite y) w
    (w = [] → res.1 = q ∧ res.2 0 = .finite x ∧ res.2 1 = .finite y) ∧
    (w ≠ [] → res.1 = (ex2RunSpec x y w).1 ∧
      res.2 0 = .finite (ex2RunSpec x y w).2.1 ∧
      res.2 1 = .finite (ex2RunSpec x y w).2.2) := by
  induction w generalizing q x y with
  | nil => simp [CopylessLinearCRA.runFrom]
  | cons s w ih =>
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    cases s with
    | a =>
      have hstep : example2CRA.runStep q
          (fun i => if i = 0 then .finite x else .finite y) .a =
          (true, fun i => if i = 0 then .finite (x + 1) else .finite y) := by
        refine Prod.ext rfl (funext fun i => ?_)
        fin_cases i
        · change evalRegUpdate MinPlusInt.minPlusSemiring
            (RegUpdate.scale MinPlusInt.minPlusSemiring 0 (.finite 1)) _ = .finite (x + 1)
          rw [evalRegUpdate_scale]
          change MinPlusInt.mul (.finite 1) (.finite x) = .finite (x + 1)
          simp [MinPlusInt.mul, _root_.add_comm]
        · change evalRegUpdate MinPlusInt.minPlusSemiring
            (RegUpdate.scale MinPlusInt.minPlusSemiring 1 (.finite 0)) _ = .finite y
          rw [evalRegUpdate_scale]
          change MinPlusInt.mul (.finite 0) (.finite y) = .finite y
          simp [MinPlusInt.mul]
      rw [CopylessLinearCRA.runFrom_cons, hstep]
      cases w with
      | nil => simp [ex2RunSpec]
      | cons s' w' => simpa [ex2RunSpec] using (ih true (x + 1) y).2 (List.cons_ne_nil s' w')
    | hash =>
      have hstep : example2CRA.runStep q
          (fun i => if i = 0 then .finite x else .finite y) .hash =
          (false, fun i => if i = 0 then .finite 0 else .finite (min x y)) := by
        refine Prod.ext rfl (funext fun i => ?_)
        fin_cases i
        · rfl
        · simp [CopylessLinearCRA.runStep, example2CRA, evalRegUpdate, ex2MinXY,
                MinPlusInt.minPlusSemiring, MinPlusInt.mul, MinPlusInt.add]
      rw [CopylessLinearCRA.runFrom_cons, hstep]
      cases w with
      | nil => simp [ex2RunSpec]
      | cons s' w' => simpa [ex2RunSpec] using (ih false 0 (min x y)).2 (List.cons_ne_nil s' w')

/-- Example 2 outputs `0` on the empty word. -/
theorem example2CRA_eval_nil : example2CRA.eval [] = .finite 0 := by
  simp [CopylessLinearCRA.eval, CopylessLinearCRA.run, example2CRA, evalOutput,
        MinPlusInt.minPlusSemiring, MinPlusInt.mul, MinPlusInt.add]

/-- Example 2 outputs `0` on any word ending with `♯`. -/
theorem example2CRA_eval_append_hash (w : List BlockSym) :
    example2CRA.eval (w ++ [.hash]) = .finite 0 := by
  simp [CopylessLinearCRA.eval, CopylessLinearCRA.run_append, CopylessLinearCRA.runFrom_cons,
        CopylessLinearCRA.runStep, example2CRA, evalOutput]

end PNP.DaviaudR23
