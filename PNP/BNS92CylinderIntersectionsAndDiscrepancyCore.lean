/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Number-on-the-Forehead Protocols, Cylinder Intersections, and the BNS92 Squaring Lemma

This module is the first of four modules formalizing László Babai, Noam Nisan, and Mario Szegedy,
*Multiparty Protocols, Pseudorandom Generators for Logspace, and Time-Space Trade-offs*,
*Journal of Computer and System Sciences* **45**(2):204–232, 1992
(`doi:10.1016/0022-0000(92)90047-m`).

It provides the multiparty Number-on-the-Forehead (NOF) communication model, cylinder
intersections, exact discrepancy theory, and the iterated Cauchy–Schwarz cylinder-elimination
lemma in pure `ℤ`/`ℚ` finite sums (requiring no measure theory or real analysis):

1. **Boolean Signs & Elementary Integer Cauchy–Schwarz (`boolSign`, `sq_sum_le_card_mul_sum_sq`,
   `pow_two_pow_sum_le`):**
   - Maps `false ↦ 1`, `true ↦ -1` in `ℤ`, turning XOR into multiplication.
   - Proves finite integer Cauchy–Schwarz `(∑ a_i)² ≤ |s| · ∑ a_i²` and its `r`-fold iterated
     power-of-two Jensen form `(∑ a_i)^{2^r} ≤ |s|^{2^r - 1} · ∑ a_i^{2^r}` for nonnegative `a_i`.
2. **NOF Protocols & Cylinder Intersections (`IsCylinder`, `CylinderIntersection`,
   `IsCylinderIntersection`, `NOFProtocol`, `nofLeaves`):**
   - Models deterministic `k`-party NOF protocol trees (`NOFProtocol k α`) with communication
     depth `cost`, evaluation `eval`, leaf count `leafCount ≤ 2 ^ cost`, and exact leaf
     decomposition `nofLeaves` into monochromatic cylinder intersections.
   - Proves the exact leaf-sum correlation decomposition (`sum_eval_eq_sum_nofLeaves`) and the
     **Fundamental NOF Discrepancy Lower Bound** (`abs_corrSum_le_two_pow_cost_mul`,
     `nof_discrepancy_lower_bound`, `nof_exact_discrepancy_lower_bound`): every `k`-party NOF
     protocol correlating with `f` satisfies `|corrSum π f| ≤ 2 ^ π.cost · maxCylDiscSum f`
     (equivalently `2 ^ π.cost ≥ |corrFrac π f| / maxCylDisc f`).
3. **BNS92 Iterated Cauchy–Schwarz Cylinder-Elimination Lemma (`cubePt`, `cubeSum`,
   `bns_iterated_cauchy_schwarz_int`, `bns_iterated_cauchy_schwarz_rat`):**
   - Proves by induction on `m = k - 1` the exact cube-norm squaring inequality eliminating all
     `k` cylinder indicators simultaneously:
     `(|α| ^ (2 * m + 1)) · |discSum f C| ^ (2 ^ m) ≤ (|α| ^ (m + 1)) ^ (2 ^ m) · cubeSum f`
     (and in normalized `ℚ` form, `(discFrac f C) ^ (2 ^ m) ≤ cubeSum f / |α| ^ (2 * m + 1)`),
     together with the coarse `(|α| ^ (m + 1)) ^ (2 ^ m - 1)` form
     (`bns_iterated_cauchy_schwarz_coarse`).
   - Also provides the `S`-bit state-transmission gadget (`NOFProtocol.sendBits`) used in the
     branching-program simulation of `PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore`.

## Modeling Boundaries

- `NOFProtocol` models deterministic protocol trees whose leaves carry constant output bits
  (`leaf out`). In conventions where a final player computes the output privately from the
  transcript without announcing it, the transcript cost differs by at most `1` bit (announcing
  the final output bit partitions each terminal node into two monochromatic cylinder
  intersections).
- Discrepancy and correlation are kept in exact `ℤ` and `ℚ` finite sums throughout so all bounds
  are algebraic and exact without floating-point or real-analytic approximations.
-/

set_option autoImplicit false

namespace PNP.BNS92CylinderIntersectionsAndDiscrepancyCore

open scoped BigOperators

/-! ## Section 1: Boolean Sign Homomorphism and Integer Cauchy–Schwarz Inequalities -/

section SignAndCauchySchwarz

/-- Sign encoding of Booleans in `ℤ`: `false ↦ 1`, `true ↦ -1`. -/
def boolSign (b : Bool) : ℤ :=
  if b then -1 else 1

/-- `boolSign false = 1`. -/
@[simp] theorem boolSign_false : boolSign false = 1 := rfl

/-- `boolSign true = -1`. -/
@[simp] theorem boolSign_true : boolSign true = -1 := rfl

/-- `boolSign` turns Boolean `xor` into integer multiplication. -/
@[simp] theorem boolSign_xor (a b : Bool) :
    boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> rfl

/-- `boolSign` squares to `1`. -/
@[simp] theorem boolSign_mul_self (b : Bool) :
    boolSign b * boolSign b = 1 := by
  cases b <;> rfl

/-- `boolSign b` has absolute value `1`. -/
@[simp] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

/-- `boolSign (!b) = -boolSign b`. -/
@[simp] theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> rfl

/-- `boolSign a * boolSign b = 1` iff `a = b`, and `-1` otherwise. -/
theorem boolSign_mul_eq_ite (a b : Bool) :
    boolSign a * boolSign b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> rfl

/-- Finite integer Cauchy–Schwarz inequality for a single vector:
`(∑ i ∈ s, a i) ^ 2 ≤ s.card * ∑ i ∈ s, (a i) ^ 2`. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (a i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
        2 * ((s.card : ℤ) * ∑ i ∈ s, (a i) ^ 2 - (∑ i ∈ s, a i) ^ 2) := by
    have h1 : ∀ i : ι,
        ∑ j ∈ s, (a i - a j) ^ 2 =
          (s.card : ℤ) * (a i) ^ 2 - 2 * a i * (∑ j ∈ s, a j) + ∑ j ∈ s, (a j) ^ 2 := by
      intro i
      have hsub : ∀ j : ι, (a i - a j) ^ 2 = (a i) ^ 2 - (2 * a i) * a j + (a j) ^ 2 := by
        intro j; ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

/-- General finite integer Cauchy–Schwarz inequality for two vectors:
`(∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2)`. -/
theorem sq_sum_mul_le_sum_sq_mul_sum_sq {ι : Type*} (s : Finset ι) (a b : ι → ℤ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i : ι,
        ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
          (a i) ^ 2 * (∑ j ∈ s, (b j) ^ 2) -
            (2 * a i * b i) * (∑ j ∈ s, a j * b j) +
            (b i) ^ 2 * (∑ j ∈ s, (a j) ^ 2) := by
      intro i
      have hsub : ∀ j : ι,
          (a i * b j - a j * b i) ^ 2 =
            (a i) ^ 2 * (b j) ^ 2 - (2 * a i * b i) * (a j * b j) +
              (b i) ^ 2 * (a j) ^ 2 := by
        intro j; ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ i ∈ s, (2 * a i * b i) = 2 * ∑ i ∈ s, a i * b i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h2]
    ring
  linarith

/-- Iterated power-of-two Jensen/Cauchy–Schwarz inequality for nonnegative integers:
`(∑ i ∈ s, a i) ^ (2 ^ r) ≤ (s.card : ℤ) ^ (2 ^ r - 1) * ∑ i ∈ s, (a i) ^ (2 ^ r)`. -/
theorem pow_two_pow_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∀ r : Nat,
      (∑ i ∈ s, a i) ^ (2 ^ r) ≤
        (s.card : ℤ) ^ (2 ^ r - 1) * ∑ i ∈ s, (a i) ^ (2 ^ r)
  | 0 => by simp
  | r + 1 => by
      have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
      have hsq : (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (a i) ^ 2 :=
        sq_sum_le_card_mul_sum_sq s a
      have hsq_nonneg : 0 ≤ (∑ i ∈ s, a i) ^ 2 := sq_nonneg _
      have hpow_step :
          ((∑ i ∈ s, a i) ^ 2) ^ (2 ^ r) ≤
            ((s.card : ℤ) * ∑ i ∈ s, (a i) ^ 2) ^ (2 ^ r) :=
        pow_le_pow_left₀ hsq_nonneg hsq (2 ^ r)
      have hih := pow_two_pow_sum_le s (fun i => (a i) ^ 2) (fun i _ => sq_nonneg (a i)) r
      have hcard_nonneg : (0 : ℤ) ≤ (s.card : ℤ) ^ (2 ^ r) := by positivity
      have hpow_exp : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have hsub_exp : 2 ^ r + (2 ^ r - 1) = 2 ^ (r + 1) - 1 := by
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
      calc
        (∑ i ∈ s, a i) ^ (2 ^ (r + 1))
            = ((∑ i ∈ s, a i) ^ 2) ^ (2 ^ r) := by rw [← pow_mul, hpow_exp]
        _ ≤ ((s.card : ℤ) * ∑ i ∈ s, (a i) ^ 2) ^ (2 ^ r) := hpow_step
        _ = (s.card : ℤ) ^ (2 ^ r) * (∑ i ∈ s, (a i) ^ 2) ^ (2 ^ r) := mul_pow _ _ _
        _ ≤ (s.card : ℤ) ^ (2 ^ r) *
              ((s.card : ℤ) ^ (2 ^ r - 1) * ∑ i ∈ s, ((a i) ^ 2) ^ (2 ^ r)) :=
              mul_le_mul_of_nonneg_left hih hcard_nonneg
        _ = (s.card : ℤ) ^ (2 ^ r + (2 ^ r - 1)) * ∑ i ∈ s, (a i) ^ (2 * 2 ^ r) := by
              rw [← mul_assoc, ← pow_add]
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [← pow_mul]
        _ = (s.card : ℤ) ^ (2 ^ (r + 1) - 1) * ∑ i ∈ s, (a i) ^ (2 ^ (r + 1)) := by
              rw [hsub_exp, hpow_exp]

end SignAndCauchySchwarz

/-! ## Section 2: `j`-Cylinders, Cylinder Intersections, and `NOFProtocol` -/

section NOFModel

/-- A function `φ : (Fin k → α) → β` is a `j`-cylinder if it does not depend on party `j`'s
input coordinate `x j`. -/
def IsCylinder {k : Nat} {α β : Type} (j : Fin k) (φ : (Fin k → α) → β) : Prop :=
  ∀ x y : Fin k → α, (∀ i : Fin k, i ≠ j → x i = y i) → φ x = φ y

/-- Every constant function is a `j`-cylinder for every `j`. -/
theorem isCylinder_const {k : Nat} {α β : Type} (j : Fin k) (b : β) :
    IsCylinder j (fun _ : Fin k → α => b) :=
  fun _ _ _ => rfl

/-- Boolean negation preserves `j`-cylinders. -/
theorem isCylinder_not {k : Nat} {α : Type} {j : Fin k} {φ : (Fin k → α) → Bool}
    (h : IsCylinder j φ) : IsCylinder j (fun x => !φ x) :=
  fun x y hxy => congrArg (!·) (h x y hxy)

/-- Pointwise conjunction of two `j`-cylinders is a `j`-cylinder. -/
theorem isCylinder_and {k : Nat} {α : Type} {j : Fin k} {φ ψ : (Fin k → α) → Bool}
    (hφ : IsCylinder j φ) (hψ : IsCylinder j ψ) :
    IsCylinder j (fun x => φ x && ψ x) :=
  fun x y hxy => by dsimp only; rw [hφ x y hxy, hψ x y hxy]

/-- Post-composition preserves `j`-cylinders. -/
theorem isCylinder_comp {k : Nat} {α β γ : Type} {j : Fin k} {φ : (Fin k → α) → β}
    (g : β → γ) (h : IsCylinder j φ) : IsCylinder j (fun x => g (φ x)) :=
  fun x y hxy => congrArg g (h x y hxy)

/-- An explicit witness that a predicate on `Fin k → α` is an intersection of `k` cylinders,
one for each party `j : Fin k`. -/
structure CylinderIntersection (k : Nat) (α : Type) where
  -- The `j`-th cylinder indicator, independent of party `j`'s input.
  cyl : Fin k → (Fin k → α) → Bool
  -- Proof that `cyl j` does not depend on coordinate `j`.
  isCyl : ∀ j : Fin k, IsCylinder j (cyl j)

/-- Membership predicate of a `CylinderIntersection k α`: `true` iff all `k` cylinder indicators
return `true`. -/
def CylinderIntersection.mem {k : Nat} {α : Type} (C : CylinderIntersection k α)
    (x : Fin k → α) : Bool :=
  decide (∀ j : Fin k, C.cyl j x = true)

/-- The full space `fun _ => true` as a `CylinderIntersection`. -/
def CylinderIntersection.univ (k : Nat) (α : Type) : CylinderIntersection k α where
  cyl _ _ := true
  isCyl j := isCylinder_const j true

/-- `CylinderIntersection.univ` accepts every input. -/
@[simp] theorem CylinderIntersection.mem_univ {k : Nat} {α : Type} (x : Fin k → α) :
    (CylinderIntersection.univ k α).mem x = true := by
  simp [CylinderIntersection.mem, CylinderIntersection.univ]

/-- Intersecting a `CylinderIntersection` with an additional `s`-cylinder yields a
`CylinderIntersection`. -/
def CylinderIntersection.interCyl {k : Nat} {α : Type} (C : CylinderIntersection k α)
    (s : Fin k) (φ : (Fin k → α) → Bool) (hφ : IsCylinder s φ) :
    CylinderIntersection k α where
  cyl j x := if j = s then C.cyl j x && φ x else C.cyl j x
  isCyl j := by
    by_cases hjs : j = s
    · subst hjs
      intro x y hxy
      simp only [↓reduceIte]
      rw [C.isCyl j x y hxy, hφ x y hxy]
    · intro x y hxy
      simp only [hjs, ↓reduceIte]
      exact C.isCyl j x y hxy

/-- Exact membership characterization of `CylinderIntersection.interCyl`. -/
@[simp] theorem CylinderIntersection.mem_interCyl {k : Nat} {α : Type}
    (C : CylinderIntersection k α) (s : Fin k) (φ : (Fin k → α) → Bool)
    (hφ : IsCylinder s φ) (x : Fin k → α) :
    (C.interCyl s φ hφ).mem x = (C.mem x && φ x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [CylinderIntersection.mem, Bool.and_eq_true, decide_eq_true_eq]
  simp only [CylinderIntersection.interCyl]
  constructor
  · intro hall
    refine ⟨fun j => ?_, ?_⟩
    · have hj := hall j
      by_cases hjs : j = s
      · subst hjs
        simp only [↓reduceIte, Bool.and_eq_true] at hj
        exact hj.1
      · simpa [hjs] using hj
    · have hs := hall s
      simp only [↓reduceIte, Bool.and_eq_true] at hs
      exact hs.2
  · rintro ⟨hall, hφx⟩ j
    by_cases hjs : j = s
    · simp only [hjs, ↓reduceIte, Bool.and_eq_true]
      exact ⟨hall s, hφx⟩
    · simp only [hjs, ↓reduceIte]
      exact hall j

/-- A Boolean predicate `P : (Fin k → α) → Bool` is a cylinder intersection if it agrees
pointwise with `C.mem` for some `C : CylinderIntersection k α`. -/
def IsCylinderIntersection {k : Nat} {α : Type} (P : (Fin k → α) → Bool) : Prop :=
  ∃ C : CylinderIntersection k α, ∀ x : Fin k → α, P x = C.mem x

/-- The constant `true` predicate is a cylinder intersection. -/
theorem isCylinderIntersection_true (k : Nat) (α : Type) :
    IsCylinderIntersection (fun _ : Fin k → α => true) :=
  ⟨CylinderIntersection.univ k α, fun x => by simp⟩

/-- Intersecting a cylinder intersection with an `s`-cylinder produces a cylinder intersection. -/
theorem isCylinderIntersection_and_cyl {k : Nat} {α : Type}
    {P φ : (Fin k → α) → Bool} {s : Fin k}
    (hP : IsCylinderIntersection P) (hφ : IsCylinder s φ) :
    IsCylinderIntersection (fun x => P x && φ x) := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨C.interCyl s φ hφ, fun x => ?_⟩
  simp [hC x]

/-- Deterministic `k`-party Number-on-the-Forehead (NOF) communication protocol tree over
per-party input space `α`. At each internal node, party `speaker` broadcasts one bit depending
only on the other `k - 1` inputs (all coordinates `i ≠ speaker`). -/
inductive NOFProtocol (k : Nat) (α : Type) where
  -- Terminal leaf returning constant Boolean output `out`.
  | leaf (out : Bool)
  -- Internal node where `speaker` sends `msg x` (independent of `x speaker`) and branches.
  | send (speaker : Fin k) (msg : (Fin k → α) → Bool)
      (indep : IsCylinder speaker msg)
      (onFalse onTrue : NOFProtocol k α)

/-- Worst-case communication cost (tree depth in transmitted bits) of a `NOFProtocol`. -/
def NOFProtocol.cost {k : Nat} {α : Type} : NOFProtocol k α → Nat
  | .leaf _ => 0
  | .send _ _ _ onFalse onTrue => 1 + max onFalse.cost onTrue.cost

/-- Exact Boolean output computed by a `NOFProtocol` on input `x : Fin k → α`. -/
def NOFProtocol.eval {k : Nat} {α : Type} : NOFProtocol k α → (Fin k → α) → Bool
  | .leaf out, _ => out
  | .send _ msg _ onFalse onTrue, x => if msg x then onTrue.eval x else onFalse.eval x

/-- Total number of leaves in a `NOFProtocol` tree. -/
def NOFProtocol.leafCount {k : Nat} {α : Type} : NOFProtocol k α → Nat
  | .leaf _ => 1
  | .send _ _ _ onFalse onTrue => onFalse.leafCount + onTrue.leafCount

/-- Every `NOFProtocol` of cost `c` has at most `2 ^ c` leaves. -/
theorem NOFProtocol.leafCount_le_two_pow_cost {k : Nat} {α : Type} :
    ∀ π : NOFProtocol k α, π.leafCount ≤ 2 ^ π.cost
  | .leaf _ => by simp [NOFProtocol.leafCount, NOFProtocol.cost]
  | .send _ _ _ l r => by
      have hl : l.leafCount ≤ 2 ^ max l.cost r.cost :=
        le_trans l.leafCount_le_two_pow_cost
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have hr : r.leafCount ≤ 2 ^ max l.cost r.cost :=
        le_trans r.leafCount_le_two_pow_cost
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      simp only [NOFProtocol.leafCount, NOFProtocol.cost, Nat.add_comm 1, Nat.pow_succ, Nat.mul_two]
      omega

/-- Exact list of `(leafIndicator, outputBit)` pairs partitioning the input space of a
`NOFProtocol`. -/
def NOFProtocol.nofLeaves {k : Nat} {α : Type} :
    NOFProtocol k α → List (((Fin k → α) → Bool) × Bool)
  | .leaf out => [(fun _ => true, out)]
  | .send _ msg _ l r =>
      (l.nofLeaves.map fun p => (fun x => p.1 x && !msg x, p.2)) ++
        (r.nofLeaves.map fun p => (fun x => p.1 x && msg x, p.2))

/-- The length of `π.nofLeaves` equals `π.leafCount`. -/
theorem NOFProtocol.nofLeaves_length {k : Nat} {α : Type} :
    ∀ π : NOFProtocol k α, π.nofLeaves.length = π.leafCount
  | .leaf _ => rfl
  | .send _ _ _ l r => by
      simp [NOFProtocol.nofLeaves, NOFProtocol.leafCount, l.nofLeaves_length, r.nofLeaves_length]

/-- Every leaf in `π.nofLeaves` is a cylinder intersection. -/
theorem NOFProtocol.nofLeaves_isCylinderIntersection {k : Nat} {α : Type} :
    ∀ (π : NOFProtocol k α), ∀ p ∈ π.nofLeaves, IsCylinderIntersection p.1
  | .leaf _, p, hp => by
      simp only [NOFProtocol.nofLeaves, List.mem_singleton] at hp
      subst hp
      exact isCylinderIntersection_true k α
  | .send s msg indep l r, p, hp => by
      simp only [NOFProtocol.nofLeaves, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact isCylinderIntersection_and_cyl
          (l.nofLeaves_isCylinderIntersection q hq) (isCylinder_not indep)
      · exact isCylinderIntersection_and_cyl
          (r.nofLeaves_isCylinderIntersection q hq) indep

/-- Exact leaf-partition sum identity: the weighted signed sum of `π.eval` equals the sum of
signed leaf sums over `π.nofLeaves`. -/
theorem NOFProtocol.sum_eval_eq_sum_nofLeaves {k : Nat} {α : Type} [Fintype α]
    (π : NOFProtocol k α) (w : (Fin k → α) → ℤ) :
    ∑ x : Fin k → α, boolSign (π.eval x) * w x =
      (π.nofLeaves.map fun p =>
        boolSign p.2 * ∑ x : Fin k → α, if p.1 x then w x else 0).sum := by
  induction π generalizing w with
  | leaf out =>
      simp [NOFProtocol.eval, NOFProtocol.nofLeaves, Finset.mul_sum]
  | send s msg indep l r ihl ihr =>
      simp only [NOFProtocol.eval, NOFProtocol.nofLeaves, List.map_append, List.sum_append,
        List.map_map]
      have hsplit :
          ∑ x : Fin k → α, boolSign (if msg x then r.eval x else l.eval x) * w x =
            (∑ x : Fin k → α, boolSign (l.eval x) * (if !msg x then w x else 0)) +
              (∑ x : Fin k → α, boolSign (r.eval x) * (if msg x then w x else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        cases msg x <;> simp
      rw [hsplit, ihl (fun x => if !msg x then w x else 0),
        ihr (fun x => if msg x then w x else 0)]
      congr 1
      · congr 1
        apply List.map_congr_left
        intro p _
        dsimp only [Function.comp]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        by_cases hp : p.1 x = true <;> by_cases hm : msg x = true <;> simp [hp, hm]
      · congr 1
        apply List.map_congr_left
        intro p _
        dsimp only [Function.comp]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        by_cases hp : p.1 x = true <;> by_cases hm : msg x = true <;> simp [hp, hm]

/-- Negating the output of every leaf of a `NOFProtocol` flips its evaluation without changing
communication cost. -/
def NOFProtocol.neg {k : Nat} {α : Type} : NOFProtocol k α → NOFProtocol k α
  | .leaf out => .leaf (!out)
  | .send s msg indep l r => .send s msg indep l.neg r.neg

/-- `π.neg` preserves communication cost. -/
@[simp] theorem NOFProtocol.cost_neg {k : Nat} {α : Type} :
    ∀ π : NOFProtocol k α, π.neg.cost = π.cost
  | .leaf _ => rfl
  | .send _ _ _ l r => by simp [NOFProtocol.neg, NOFProtocol.cost, l.cost_neg, r.cost_neg]

/-- `π.neg` evaluates to `!π.eval x`. -/
@[simp] theorem NOFProtocol.eval_neg {k : Nat} {α : Type} (π : NOFProtocol k α)
    (x : Fin k → α) : π.neg.eval x = !π.eval x := by
  induction π with
  | leaf _ => rfl
  | send _ msg _ l r ihl ihr =>
      simp only [NOFProtocol.neg, NOFProtocol.eval]
      cases msg x <;> simp [ihl, ihr]

/-- Speaker `p` transmits the low `d` bits of `val x` (an `p`-cylinder natural number),
branching to `cont ⟨val x % 2 ^ d, _⟩`. -/
def NOFProtocol.sendBits {k : Nat} {α : Type} (p : Fin k)
    (val : (Fin k → α) → Nat) (hindep : IsCylinder p val) :
    (d : Nat) → (Fin (2 ^ d) → NOFProtocol k α) → NOFProtocol k α
  | 0, cont => cont ⟨0, by norm_num⟩
  | d + 1, cont =>
      NOFProtocol.send p (fun x => (val x / 2 ^ d) % 2 == 1)
        (isCylinder_comp (fun v => (v / 2 ^ d) % 2 == 1) hindep)
        (NOFProtocol.sendBits p val hindep d fun lo =>
          cont ⟨lo.val, lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))⟩)
        (NOFProtocol.sendBits p val hindep d fun lo =>
          cont ⟨2 ^ d + lo.val, by
            have hlt := lo.isLt
            rw [Nat.pow_succ, Nat.mul_two]
            omega⟩)

/-- Exact evaluation of `NOFProtocol.sendBits`: selects branch `val x % 2 ^ d`. -/
theorem NOFProtocol.eval_sendBits {k : Nat} {α : Type} (p : Fin k)
    (val : (Fin k → α) → Nat) (hindep : IsCylinder p val) :
    ∀ (d : Nat) (cont : Fin (2 ^ d) → NOFProtocol k α) (x : Fin k → α),
      (NOFProtocol.sendBits p val hindep d cont).eval x =
        (cont ⟨val x % 2 ^ d, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩).eval x
  | 0, cont, x => by
      simp only [NOFProtocol.sendBits]
      congr 2
      exact Fin.ext (by simp [Nat.mod_one])
  | d + 1, cont, x => by
      simp only [NOFProtocol.sendBits, NOFProtocol.eval]
      have hdecomp : val x % 2 ^ (d + 1) = (val x / 2 ^ d % 2) * 2 ^ d + val x % 2 ^ d := by
        have hpos : 0 < 2 ^ d := Nat.pow_pos (by omega)
        have h1 : val x = 2 ^ d * (val x / 2 ^ d) + val x % 2 ^ d :=
          (Nat.div_add_mod (val x) (2 ^ d)).symm
        have h2 : val x / 2 ^ d = 2 * ((val x / 2 ^ d) / 2) + (val x / 2 ^ d) % 2 :=
          (Nat.div_add_mod (val x / 2 ^ d) 2).symm
        have h3 : val x =
            2 ^ (d + 1) * ((val x / 2 ^ d) / 2) +
              ((val x / 2 ^ d % 2) * 2 ^ d + val x % 2 ^ d) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2]
          calc
            val x = 2 ^ d * (2 * ((val x / 2 ^ d) / 2) + (val x / 2 ^ d) % 2) + val x % 2 ^ d := by
              rw [← h2]; exact h1
            _ = 2 * 2 ^ d * ((val x / 2 ^ d) / 2) +
                  ((val x / 2 ^ d % 2) * 2 ^ d + val x % 2 ^ d) := by ring
        have hlt : (val x / 2 ^ d % 2) * 2 ^ d + val x % 2 ^ d < 2 ^ (d + 1) := by
          have hm1 : val x / 2 ^ d % 2 ≤ 1 := by omega
          have hm2 : val x % 2 ^ d < 2 ^ d := Nat.mod_lt _ hpos
          rw [Nat.pow_succ, Nat.mul_two]
          nlinarith
        conv_lhs => rw [h3]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rcases Nat.mod_two_eq_zero_or_one (val x / 2 ^ d) with hbit | hbit
      · simp only [hbit, beq_iff_eq, zero_ne_one, ↓reduceIte]
        rw [NOFProtocol.eval_sendBits p val hindep d]
        congr 2
        apply Fin.ext
        dsimp only
        rw [hdecomp, hbit]
        simp
      · simp only [hbit, beq_iff_eq, ↓reduceIte]
        rw [NOFProtocol.eval_sendBits p val hindep d]
        congr 2
        apply Fin.ext
        dsimp only
        rw [hdecomp, hbit]
        simp

/-- Cost bound for `NOFProtocol.sendBits`: adds `d` bits to any uniform continuation bound `B`. -/
theorem NOFProtocol.cost_sendBits_le {k : Nat} {α : Type} (p : Fin k)
    (val : (Fin k → α) → Nat) (hindep : IsCylinder p val) :
    ∀ (d B : Nat) (cont : Fin (2 ^ d) → NOFProtocol k α),
      (∀ v : Fin (2 ^ d), (cont v).cost ≤ B) →
      (NOFProtocol.sendBits p val hindep d cont).cost ≤ d + B
  | 0, B, cont, hB => by
      simpa [NOFProtocol.sendBits] using hB ⟨0, by norm_num⟩
  | d + 1, B, cont, hB => by
      simp only [NOFProtocol.sendBits, NOFProtocol.cost]
      have hl := NOFProtocol.cost_sendBits_le p val hindep d B
        (fun lo => cont ⟨lo.val, lt_of_lt_of_le lo.isLt
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))⟩)
        (fun lo => hB _)
      have hr := NOFProtocol.cost_sendBits_le p val hindep d B
        (fun lo => cont ⟨2 ^ d + lo.val, by
          have hlt := lo.isLt; rw [Nat.pow_succ, Nat.mul_two]; omega⟩)
        (fun lo => hB _)
      omega

end NOFModel

/-! ## Section 3: Exact Signed Discrepancy and Fundamental NOF Discrepancy Lower Bound -/

section DiscrepancyMethod

/-- Exact integer signed discrepancy of `f` over a subset predicate `C`:
`discSum f C = |∑ x, if C x then (-1)^{f x} else 0|`. -/
def discSum {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) (C : (Fin k → α) → Bool) : ℤ :=
  |∑ x : Fin k → α, if C x then boolSign (f x) else 0|

/-- `discSum f C` is always nonnegative. -/
theorem discSum_nonneg {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) (C : (Fin k → α) → Bool) :
    0 ≤ discSum f C :=
  abs_nonneg _

/-- Exact rational normalized discrepancy `discSum f C / |α|^k`. -/
def discFrac {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) (C : (Fin k → α) → Bool) : ℚ :=
  (discSum f C : ℚ) / ((Fintype.card α : ℚ) ^ k)

/-- `discFrac f C` is always nonnegative. -/
theorem discFrac_nonneg {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) (C : (Fin k → α) → Bool) :
    0 ≤ discFrac f C := by
  unfold discFrac
  apply div_nonneg
  · exact_mod_cast discSum_nonneg f C
  · positivity

/-- Exact signed correlation sum of protocol `π` with Boolean function `f`:
`corrSum π f = ∑ x, (-1)^{π.eval x} · (-1)^{f x} = #{π(x) = f(x)} - #{π(x) ≠ f(x)}`. -/
def corrSum {k : Nat} {α : Type} [Fintype α]
    (π : NOFProtocol k α) (f : (Fin k → α) → Bool) : ℤ :=
  ∑ x : Fin k → α, boolSign (π.eval x) * boolSign (f x)

/-- Exact rational correlation `|corrSum π f| / |α|^k` of `π` with `f`. -/
def corrFrac {k : Nat} {α : Type} [Fintype α]
    (π : NOFProtocol k α) (f : (Fin k → α) → Bool) : ℚ :=
  (|corrSum π f| : ℚ) / ((Fintype.card α : ℚ) ^ k)

/-- Exact computation (`∀ x, π.eval x = f x`) achieves full correlation `|α|^k`. -/
theorem corrSum_of_exact {k : Nat} {α : Type} [Fintype α]
    (π : NOFProtocol k α) (f : (Fin k → α) → Bool)
    (heq : ∀ x : Fin k → α, π.eval x = f x) :
    corrSum π f = (Fintype.card α : ℤ) ^ k := by
  unfold corrSum
  have hterm : ∀ x : Fin k → α, boolSign (π.eval x) * boolSign (f x) = 1 := by
    intro x
    rw [heq x, boolSign_mul_self]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  simp

/-- Relating `corrSum` to agreement count:
`corrSum π f = 2 * #{x | π.eval x = f x} - |α|^k`. -/
theorem corrSum_eq_two_mul_agree_sub_card {k : Nat} {α : Type} [Fintype α]
    (π : NOFProtocol k α) (f : (Fin k → α) → Bool) :
    corrSum π f =
      2 * ((Finset.univ.filter fun x : Fin k → α => π.eval x = f x).card : ℤ) -
        (Fintype.card α : ℤ) ^ k := by
  unfold corrSum
  have h1 : ∀ x : Fin k → α,
      boolSign (π.eval x) * boolSign (f x) = (if π.eval x = f x then (2 : ℤ) else 0) - 1 := by
    intro x
    rw [boolSign_mul_eq_ite]
    split_ifs <;> norm_num
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  simp [mul_comm]

/-- Relating `corrFrac` to agreement advantage `2 · |Pr[π(x) = f(x)] - 1/2|`. -/
theorem corrFrac_eq_two_mul_adv {k : Nat} {α : Type} [Fintype α] [Nonempty α]
    (π : NOFProtocol k α) (f : (Fin k → α) → Bool) :
    corrFrac π f =
      2 * |(((Finset.univ.filter fun x : Fin k → α => π.eval x = f x).card : ℚ) /
            ((Fintype.card α : ℚ) ^ k)) - 1 / 2| := by
  unfold corrFrac
  have hcard_pos : (0 : ℚ) < (Fintype.card α : ℚ) ^ k := by
    have : 0 < Fintype.card α := Fintype.card_pos
    positivity
  have hcard_ne : (Fintype.card α : ℚ) ^ k ≠ 0 := ne_of_gt hcard_pos
  rw [corrSum_eq_two_mul_agree_sub_card]
  push_cast
  have hrew :
      2 * ((Finset.univ.filter fun x : Fin k → α => π.eval x = f x).card : ℚ) -
        (Fintype.card α : ℚ) ^ k =
      2 * ((Fintype.card α : ℚ) ^ k) *
        ((((Finset.univ.filter fun x : Fin k → α => π.eval x = f x).card : ℚ) /
          ((Fintype.card α : ℚ) ^ k)) - 1 / 2) := by
    field_simp [hcard_ne]
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 * (Fintype.card α : ℚ) ^ k)]
  field_simp [hcard_ne]

/-- Auxiliary triangle inequality for integer list sums. -/
private theorem abs_list_sum_le {ι : Type*} (l : List ι) (g : ι → ℤ) :
    |(l.map g).sum| ≤ (l.map fun x => |g x|).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (abs_add_le _ _) (add_le_add le_rfl ih)

/-- Auxiliary uniform upper bound on a mapped list sum. -/
private theorem list_sum_le_length_mul {ι : Type*} (l : List ι) (g : ι → ℤ) (B : ℤ)
    (hB : ∀ x ∈ l, g x ≤ B) :
    (l.map g).sum ≤ (l.length : ℤ) * B := by
  induction l with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha : g a ≤ B := hB a (List.mem_cons_self ..)
      have hxs : (xs.map g).sum ≤ (xs.length : ℤ) * B :=
        ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
      linarith

/-- **Fundamental NOF Discrepancy Lower Bound (Universal Bound Form):**
If every cylinder intersection `C` has `discSum f C ≤ D` (`0 ≤ D`), then every `k`-party NOF
protocol `π` satisfies `|corrSum π f| ≤ 2 ^ π.cost * D`. -/
theorem abs_corrSum_le_two_pow_cost_mul {k : Nat} {α : Type} [Fintype α]
    (π : NOFProtocol k α) (f : (Fin k → α) → Bool) (D : ℤ) (hD : 0 ≤ D)
    (hdisc : ∀ C : (Fin k → α) → Bool, IsCylinderIntersection C → discSum f C ≤ D) :
    |corrSum π f| ≤ (2 ^ π.cost : ℤ) * D := by
  have hsum := π.sum_eval_eq_sum_nofLeaves (fun x => boolSign (f x))
  change |∑ x : Fin k → α, boolSign (π.eval x) * boolSign (f x)| ≤ _
  rw [hsum]
  have htri := abs_list_sum_le π.nofLeaves
    (fun p => boolSign p.2 * ∑ x : Fin k → α, if p.1 x then boolSign (f x) else 0)
  have hterm : ∀ p ∈ π.nofLeaves,
      |boolSign p.2 * ∑ x : Fin k → α, if p.1 x then boolSign (f x) else 0| ≤ D := by
    intro p hp
    rw [abs_mul, abs_boolSign, one_mul]
    exact hdisc p.1 (π.nofLeaves_isCylinderIntersection p hp)
  have hlen : (π.nofLeaves.length : ℤ) ≤ (2 ^ π.cost : ℤ) := by
    rw [π.nofLeaves_length]
    exact_mod_cast π.leafCount_le_two_pow_cost
  calc
    |(π.nofLeaves.map fun p =>
        boolSign p.2 * ∑ x : Fin k → α, if p.1 x then boolSign (f x) else 0).sum|
        ≤ (π.nofLeaves.map fun p =>
            |boolSign p.2 * ∑ x : Fin k → α, if p.1 x then boolSign (f x) else 0|).sum := htri
    _ ≤ (π.nofLeaves.length : ℤ) * D := list_sum_le_length_mul _ _ D hterm
    _ ≤ (2 ^ π.cost : ℤ) * D := mul_le_mul_of_nonneg_right hlen hD

/-- Maximum cylinder-intersection signed discrepancy sum `max_C discSum f C` over all cylinder
intersections `C : (Fin k → α) → Bool`. -/
noncomputable def maxCylDiscSum {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) : ℤ := by
  classical
  exact ((Finset.univ : Finset ((Fin k → α) → Bool)).filter IsCylinderIntersection).sup'
    ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCylinderIntersection_true k α⟩⟩
    (fun C => discSum f C)

/-- Maximum normalized cylinder-intersection discrepancy `max_C discFrac f C`. -/
noncomputable def maxCylDisc {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) : ℚ :=
  (maxCylDiscSum f : ℚ) / ((Fintype.card α : ℚ) ^ k)

/-- Every cylinder intersection `C` satisfies `discSum f C ≤ maxCylDiscSum f`. -/
theorem discSum_le_maxCylDiscSum {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) {C : (Fin k → α) → Bool} (hC : IsCylinderIntersection C) :
    discSum f C ≤ maxCylDiscSum f := by
  classical
  unfold maxCylDiscSum
  exact Finset.le_sup' (f := fun P => discSum f P)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)

/-- `maxCylDiscSum f` is always nonnegative. -/
theorem maxCylDiscSum_nonneg {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) : 0 ≤ maxCylDiscSum f :=
  le_trans (discSum_nonneg f (fun _ => true))
    (discSum_le_maxCylDiscSum f (isCylinderIntersection_true k α))

/-- `maxCylDiscSum f` is attained by some cylinder intersection `C`. -/
theorem maxCylDiscSum_attained {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) :
    ∃ C : (Fin k → α) → Bool, IsCylinderIntersection C ∧ maxCylDiscSum f = discSum f C := by
  classical
  unfold maxCylDiscSum
  obtain ⟨C, hCS, hCeq⟩ := Finset.exists_mem_eq_sup'
    (⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCylinderIntersection_true k α⟩⟩ :
      ((Finset.univ : Finset ((Fin k → α) → Bool)).filter IsCylinderIntersection).Nonempty)
    (fun P => discSum f P)
  exact ⟨C, (Finset.mem_filter.mp hCS).2, hCeq⟩

/-- `maxCylDiscSum f` is bounded above by any uniform bound `D` on cylinder intersections. -/
theorem maxCylDiscSum_le {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) (D : ℤ)
    (hD : ∀ C : (Fin k → α) → Bool, IsCylinderIntersection C → discSum f C ≤ D) :
    maxCylDiscSum f ≤ D := by
  classical
  unfold maxCylDiscSum
  apply Finset.sup'_le
  intro C hC
  exact hD C (Finset.mem_filter.mp hC).2

/-- Every cylinder intersection `C` satisfies `discFrac f C ≤ maxCylDisc f`. -/
theorem discFrac_le_maxCylDisc {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) {C : (Fin k → α) → Bool} (hC : IsCylinderIntersection C) :
    discFrac f C ≤ maxCylDisc f := by
  unfold discFrac maxCylDisc
  apply div_le_div_of_nonneg_right
  · exact_mod_cast discSum_le_maxCylDiscSum f hC
  · positivity

/-- `maxCylDisc f` is always nonnegative. -/
theorem maxCylDisc_nonneg {k : Nat} {α : Type} [Fintype α]
    (f : (Fin k → α) → Bool) : 0 ≤ maxCylDisc f := by
  unfold maxCylDisc
  apply div_nonneg
  · exact_mod_cast maxCylDiscSum_nonneg f
  · positivity

/-- **Fundamental NOF Discrepancy Lower Bound (Rational Correlation Form):**
Every `k`-party NOF protocol `π` satisfies `corrFrac π f ≤ 2 ^ π.cost · maxCylDisc f`.
Equivalently, if `corrFrac π f ≥ ε` and `maxCylDisc f > 0`, then
`2 ^ π.cost ≥ ε / maxCylDisc f`. -/
theorem nof_discrepancy_lower_bound {k : Nat} {α : Type} [Fintype α]
    (π : NOFProtocol k α) (f : (Fin k → α) → Bool) :
    corrFrac π f ≤ (2 ^ π.cost : ℚ) * maxCylDisc f := by
  unfold corrFrac maxCylDisc
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := abs_corrSum_le_two_pow_cost_mul π f (maxCylDiscSum f) (maxCylDiscSum_nonneg f)
    (fun C hC => discSum_le_maxCylDiscSum f hC)
  exact_mod_cast h

/-- **Exact-Computation NOF Discrepancy Lower Bound:**
Any `k`-party NOF protocol computing `f` exactly on a nonempty domain satisfies
`1 ≤ 2 ^ π.cost · maxCylDisc f`, i.e., `(|α| ^ k) ≤ 2 ^ π.cost · maxCylDiscSum f`. -/
theorem nof_exact_discrepancy_lower_bound {k : Nat} {α : Type} [Fintype α] [Nonempty α]
    (π : NOFProtocol k α) (f : (Fin k → α) → Bool)
    (heq : ∀ x : Fin k → α, π.eval x = f x) :
    (1 : ℚ) ≤ (2 ^ π.cost : ℚ) * maxCylDisc f := by
  have h := nof_discrepancy_lower_bound π f
  unfold corrFrac at h
  rw [corrSum_of_exact π f heq] at h
  have hpos : (0 : ℚ) < (Fintype.card α : ℚ) ^ k := by
    have : 0 < Fintype.card α := Fintype.card_pos
    positivity
  push_cast at h
  rw [abs_of_pos hpos, div_self (ne_of_gt hpos)] at h
  exact h

end DiscrepancyMethod

/-! ## Section 4: BNS92 Iterated Cauchy–Schwarz Cylinder-Elimination Lemma -/

section BNSSquaringLemma

/-- Explicit equivalence splitting `Fin (m + 1) → β` into its head `β` and tail `Fin m → β`
via `Fin.cons`. -/
def finConsEquiv (m : Nat) (β : Type) : (β × (Fin m → β)) ≃ (Fin (m + 1) → β) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by
    ext
    · simp
    · simp [Fin.tail]
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [Fin.tail]

/-- `(m + 1)`-party input constructed from `m` vertex pairs `P : Fin m → α × α`, a cube corner
selector `b : Fin m → Bool`, and the final party's input `y : α`. -/
def cubePt {α : Type} :
    {m : Nat} → (Fin m → α × α) → (Fin m → Bool) → α → (Fin (m + 1) → α)
  | 0, _, _, y => fun _ => y
  | _ + 1, P, b, y =>
      Fin.cons (if b 0 then (P 0).2 else (P 0).1) (cubePt (Fin.tail P) (Fin.tail b) y)

/-- Explicit value of `cubePt P b y` at the first `m` coordinates `i.castSucc`. -/
theorem cubePt_castSucc {α : Type} :
    ∀ {m : Nat} (P : Fin m → α × α) (b : Fin m → Bool) (y : α) (i : Fin m),
      cubePt P b y i.castSucc = if b i then (P i).2 else (P i).1
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, P, b, y, i => by
      refine Fin.cases ?_ ?_ i
      · simp [cubePt]
      · intro j
        change cubePt (Fin.tail P) (Fin.tail b) y j.castSucc = _
        rw [cubePt_castSucc]
        rfl

/-- Explicit value of `cubePt P b y` at the last coordinate `Fin.last m`. -/
theorem cubePt_last {α : Type} :
    ∀ {m : Nat} (P : Fin m → α × α) (b : Fin m → Bool) (y : α),
      cubePt P b y (Fin.last m) = y
  | 0, _, _, _ => rfl
  | m + 1, P, b, y => by
      change cubePt (Fin.tail P) (Fin.tail b) y (Fin.last m) = y
      exact cubePt_last (Fin.tail P) (Fin.tail b) y

/-- The BNS92 `(m)`-cube signed sum of an `(m + 1)`-party Boolean function `f`:
`cubeSum f = ∑_{P : Fin m → α × α} |∑_{y : α} ∏_{b : Fin m → Bool} (-1)^{f (cubePt P b y)}|`. -/
def cubeSum {m : Nat} {α : Type} [Fintype α] (f : (Fin (m + 1) → α) → Bool) : ℤ :=
  ∑ P : Fin m → α × α,
    |∑ y : α, ∏ b : Fin m → Bool, boolSign (f (cubePt P b y))|

/-- `cubeSum f` is always nonnegative. -/
theorem cubeSum_nonneg {m : Nat} {α : Type} [Fintype α] (f : (Fin (m + 1) → α) → Bool) :
    0 ≤ cubeSum f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Auxiliary single-step recursion for `cubeSum`: peeling off coordinate `0` splits `cubeSum f`
into a sum over `(x₀, x₁) : α × α` of `cubeSum` on the XOR-paired `m`-party function. -/
theorem cubeSum_succ {m : Nat} {α : Type} [Fintype α] (f : (Fin (m + 2) → α) → Bool) :
    cubeSum f =
      ∑ p : α × α,
        cubeSum (fun x' : Fin (m + 1) → α =>
          xor (f (Fin.cons p.1 x')) (f (Fin.cons p.2 x'))) := by
  unfold cubeSum
  rw [← Fintype.sum_equiv (finConsEquiv m (α × α)) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro P' _
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [← Fintype.prod_equiv (finConsEquiv m Bool) _ _ (fun _ => rfl)]
  rw [Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b' _
  simp [cubePt, finConsEquiv, Fin.tail_cons, boolSign_xor, mul_comm]

/-- Restricting an `(m + 2)`-party `CylinderIntersection` to a pair `p : α × α` at coordinate `0`
by intersecting the two slices yields an `(m + 1)`-party `CylinderIntersection`. -/
def CylinderIntersection.pairCons {m : Nat} {α : Type}
    (C : CylinderIntersection (m + 2) α) (p : α × α) :
    CylinderIntersection (m + 1) α where
  cyl j x' := C.cyl j.succ (Fin.cons p.1 x') && C.cyl j.succ (Fin.cons p.2 x')
  isCyl j x' y' hxy := by
    have h1 : C.cyl j.succ (Fin.cons p.1 x') = C.cyl j.succ (Fin.cons p.1 y') := by
      apply C.isCyl j.succ
      intro i
      refine Fin.cases ?_ ?_ i
      · intro _; simp
      · intro r hr
        simp only [Fin.cons_succ]
        exact hxy r (fun heq => hr (congrArg Fin.succ heq))
    have h2 : C.cyl j.succ (Fin.cons p.2 x') = C.cyl j.succ (Fin.cons p.2 y') := by
      apply C.isCyl j.succ
      intro i
      refine Fin.cases ?_ ?_ i
      · intro _; simp
      · intro r hr
        simp only [Fin.cons_succ]
        exact hxy r (fun heq => hr (congrArg Fin.succ heq))
    dsimp only
    rw [h1, h2]

/-- Single cylinder-elimination Cauchy–Schwarz step (`m + 2` parties → `m + 1` parties):
eliminates `C.cyl 0` by squaring over the remaining `m + 1` coordinates, doubling coordinate `0`
into `(x₀, x₁) : α × α` and producing `C.pairCons p` for each pair `p`. -/
private theorem bns_single_elimination_step {m : Nat} {α : Type} [Fintype α]
    (f : (Fin (m + 2) → α) → Bool) (C : CylinderIntersection (m + 2) α) :
    (discSum f C.mem) ^ 2 ≤
      (Fintype.card α : ℤ) ^ (m + 1) *
        ∑ p : α × α,
          discSum
            (fun x' : Fin (m + 1) → α => xor (f (Fin.cons p.1 x')) (f (Fin.cons p.2 x')))
            (C.pairCons p).mem := by
  by_cases hα : IsEmpty α
  · have : IsEmpty (Fin (m + 2) → α) := ⟨fun x => hα.false (x 0)⟩
    have : IsEmpty (α × α) := ⟨fun p => hα.false p.1⟩
    simp [discSum]
  · rw [not_isEmpty_iff] at hα
    obtain ⟨a₀⟩ := hα
    let c0 : (Fin (m + 1) → α) → Bool := fun x' => C.cyl 0 (Fin.cons a₀ x')
    let crest : α → (Fin (m + 1) → α) → Bool := fun x₀ x' =>
      decide (∀ j : Fin (m + 1), C.cyl j.succ (Fin.cons x₀ x') = true)
    have hmem_split : ∀ (x₀ : α) (x' : Fin (m + 1) → α),
        C.mem (Fin.cons x₀ x') = (c0 x' && crest x₀ x') := by
      intro x₀ x'
      apply Bool.eq_iff_iff.mpr
      simp only [CylinderIntersection.mem, c0, crest, Bool.and_eq_true]
      rw [decide_eq_true_eq, decide_eq_true_eq]
      have hc0 : C.cyl 0 (Fin.cons x₀ x') = C.cyl 0 (Fin.cons a₀ x') := by
        apply C.isCyl 0
        intro i
        refine Fin.cases ?_ ?_ i
        · intro hi; exact absurd rfl hi
        · intro j _; simp
      constructor
      · intro hall
        exact ⟨hc0 ▸ hall 0, fun j => hall j.succ⟩
      · rintro ⟨h0, hrest⟩ i
        refine Fin.cases ?_ ?_ i
        · exact hc0.symm ▸ h0
        · exact hrest
    let G : (Fin (m + 1) → α) → ℤ := fun x' =>
      ∑ x₀ : α, if crest x₀ x' then boolSign (f (Fin.cons x₀ x')) else 0
    have hsum_eq :
        ∑ x : Fin (m + 2) → α, (if C.mem x then boolSign (f x) else 0) =
          ∑ x' ∈ (Finset.univ : Finset (Fin (m + 1) → α)).filter (fun x' => c0 x' = true), G x' := by
      rw [← Fintype.sum_equiv (finConsEquiv (m + 1) α) _ _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x' _
      simp only [finConsEquiv, Equiv.coe_fn_mk, hmem_split]
      by_cases hc : c0 x' = true
      · simp [hc, G]
      · simp [hc]
    let S := (Finset.univ : Finset (Fin (m + 1) → α)).filter (fun x' => c0 x' = true)
    have hcs := sq_sum_le_card_mul_sum_sq S G
    have hScard : (S.card : ℤ) ≤ (Fintype.card α : ℤ) ^ (m + 1) := by
      have hle : S.card ≤ (Finset.univ : Finset (Fin (m + 1) → α)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hGsq_le : ∑ x' ∈ S, (G x') ^ 2 ≤ ∑ x' : Fin (m + 1) → α, (G x') ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun x' => sq_nonneg (G x'))
    have hGsq_nonneg : 0 ≤ ∑ x' ∈ S, (G x') ^ 2 :=
      Finset.sum_nonneg fun x' _ => sq_nonneg (G x')
    have hpow_nonneg : (0 : ℤ) ≤ (Fintype.card α : ℤ) ^ (m + 1) := by positivity
    have hexpand_Gsq :
        ∑ x' : Fin (m + 1) → α, (G x') ^ 2 =
          ∑ p : α × α,
            ∑ x' : Fin (m + 1) → α,
              if (crest p.1 x' && crest p.2 x') then
                boolSign (xor (f (Fin.cons p.1 x')) (f (Fin.cons p.2 x')))
              else 0 := by
      have hterm : ∀ x' : Fin (m + 1) → α,
          (G x') ^ 2 =
            ∑ p : α × α,
              if (crest p.1 x' && crest p.2 x') then
                boolSign (xor (f (Fin.cons p.1 x')) (f (Fin.cons p.2 x')))
              else 0 := by
        intro x'
        dsimp only [G]
        rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro x₀ _
        apply Finset.sum_congr rfl
        intro x₁ _
        by_cases h1 : crest x₀ x' = true <;> by_cases h2 : crest x₁ x' = true <;>
          simp [h1, h2, boolSign_xor]
      simp_rw [hterm]
      rw [Finset.sum_comm]
    have hcrest_eq : ∀ (p : α × α) (x' : Fin (m + 1) → α),
        (crest p.1 x' && crest p.2 x') = (C.pairCons p).mem x' := by
      intro p x'
      apply Bool.eq_iff_iff.mpr
      simp only [crest, CylinderIntersection.mem, CylinderIntersection.pairCons, Bool.and_eq_true]
      rw [decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ j => ⟨h1 j, h2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
    have hle_abs :
        ∑ x' : Fin (m + 1) → α, (G x') ^ 2 ≤
          ∑ p : α × α,
            discSum
              (fun x' : Fin (m + 1) → α => xor (f (Fin.cons p.1 x')) (f (Fin.cons p.2 x')))
              (C.pairCons p).mem := by
      rw [hexpand_Gsq]
      apply Finset.sum_le_sum
      intro p _
      unfold discSum
      simp_rw [← hcrest_eq p]
      exact le_abs_self _
    calc
      (discSum f C.mem) ^ 2
          = (∑ x : Fin (m + 2) → α, if C.mem x then boolSign (f x) else 0) ^ 2 := by
              unfold discSum; exact sq_abs _
      _ = (∑ x' ∈ S, G x') ^ 2 := by rw [hsum_eq]
      _ ≤ (S.card : ℤ) * ∑ x' ∈ S, (G x') ^ 2 := hcs
      _ ≤ (Fintype.card α : ℤ) ^ (m + 1) * ∑ x' ∈ S, (G x') ^ 2 :=
            mul_le_mul_of_nonneg_right hScard hGsq_nonneg
      _ ≤ (Fintype.card α : ℤ) ^ (m + 1) * ∑ x' : Fin (m + 1) → α, (G x') ^ 2 :=
            mul_le_mul_of_nonneg_left hGsq_le hpow_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left hle_abs hpow_nonneg

/-- Exact exponent of `|α|` in the integer BNS92 iterated Cauchy–Schwarz inequality:
`bnsExp m = (m + 1) * 2 ^ m - (2 * m + 1)`. -/
def bnsExp (m : Nat) : Nat :=
  (m + 1) * 2 ^ m - (2 * m + 1)

/-- Elementary identity `2 * m + 1 ≤ (m + 1) * 2 ^ m` for every `m : Nat`. -/
theorem two_mul_add_one_le_mul_two_pow : ∀ m : Nat, 2 * m + 1 ≤ (m + 1) * 2 ^ m
  | 0 => by norm_num
  | m + 1 => by
      have ih := two_mul_add_one_le_mul_two_pow m
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [Nat.pow_succ, Nat.mul_two]
      nlinarith

/-- Exact additive identity `bnsExp m + (2 * m + 1) = (m + 1) * 2 ^ m`. -/
theorem bnsExp_add (m : Nat) : bnsExp m + (2 * m + 1) = (m + 1) * 2 ^ m :=
  Nat.sub_add_cancel (two_mul_add_one_le_mul_two_pow m)

/-- Exact recurrence for `bnsExp`:
`bnsExp (m + 1) = (m + 1) * 2 ^ m + 2 * (2 ^ m - 1) + bnsExp m`. -/
theorem bnsExp_succ (m : Nat) :
    bnsExp (m + 1) = (m + 1) * 2 ^ m + 2 * (2 ^ m - 1) + bnsExp m := by
  have h1 := bnsExp_add m
  have h2 := bnsExp_add (m + 1)
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hmul : (m + 1 + 1) * 2 ^ (m + 1) = 2 * ((m + 1) * 2 ^ m) + 2 * 2 ^ m := by ring
  rw [hmul] at h2
  omega

/-- **BNS92 Iterated Cauchy–Schwarz Cylinder-Elimination Lemma (Exact Integer Exponent Form):**
For every `m : Nat` (`k = m + 1` parties), every finite input alphabet `α`, every Boolean
function `f : (Fin (m + 1) → α) → Bool`, and every cylinder intersection `C`:
`(discSum f C) ^ (2 ^ m) ≤ |α| ^ bnsExp m * cubeSum f`. -/
theorem bns_iterated_cauchy_schwarz_pow {α : Type} [Fintype α] :
    ∀ {m : Nat} (f : (Fin (m + 1) → α) → Bool) (C : CylinderIntersection (m + 1) α),
      (discSum f C.mem) ^ (2 ^ m) ≤ (Fintype.card α : ℤ) ^ (bnsExp m) * cubeSum f
  | 0, f, C => by
      simp only [pow_zero, pow_one, bnsExp, Nat.zero_add, Nat.mul_zero, Nat.sub_self, one_mul]
      -- For `k = 1`, `C.cyl 0` does not depend on coordinate `0`, so it is constant on `Fin 1 → α`.
      unfold discSum cubeSum
      have huniq : ∀ y : α,
          (∏ b : Fin 0 → Bool, boolSign (f (cubePt (fun i => Fin.elim0 i) b y))) =
            boolSign (f fun _ => y) := by
        intro y
        have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
          ext b
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          funext i
          exact Fin.elim0 i
        rw [hcard, Finset.prod_singleton]
        rfl
      have hcube :
          (∑ P : Fin 0 → α × α, |∑ y : α, ∏ b : Fin 0 → Bool, boolSign (f (cubePt P b y))|) =
            |∑ y : α, boolSign (f fun _ => y)| := by
        have hP : (Finset.univ : Finset (Fin 0 → α × α)) = {Fin.elim0} := by
          ext P
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          funext i
          exact Fin.elim0 i
        rw [hP, Finset.sum_singleton]
        congr 1
        apply Finset.sum_congr rfl
        intro y _
        exact huniq y
      rw [hcube]
      by_cases hα : IsEmpty α
      · have : IsEmpty (Fin 1 → α) := ⟨fun x => hα.false (x 0)⟩
        simp
      · rw [not_isEmpty_iff] at hα
        obtain ⟨a₀⟩ := hα
        have hconst : ∀ x : Fin 1 → α, C.mem x = C.cyl 0 (fun _ => a₀) := by
          intro x
          have h0 : C.cyl 0 x = C.cyl 0 (fun _ => a₀) := by
            apply C.isCyl 0
            intro i hi
            exact absurd (Fin.ext (by omega) : i = 0) hi
          apply Bool.eq_iff_iff.mpr
          simp only [CylinderIntersection.mem]
          rw [decide_eq_true_eq]
          constructor
          · intro hall; rw [← h0]; exact hall 0
          · intro h j; rw [show j = 0 from Fin.ext (by omega), h0]; exact h
        simp_rw [hconst]
        by_cases hc : C.cyl 0 (fun _ => a₀) = true
        · simp only [hc, ↓reduceIte]
          have heq :
              (∑ x : Fin 1 → α, boolSign (f x)) = ∑ y : α, boolSign (f fun _ => y) := by
            let e : α ≃ (Fin 1 → α) :=
              { toFun := fun y _ => y
                invFun := fun x => x 0
                left_inv := fun _ => rfl
                right_inv := fun x => by ext i; rw [show i = 0 from Fin.ext (by omega)] }
            exact (Fintype.sum_equiv e (fun y => boolSign (f fun _ => y))
              (fun x => boolSign (f x)) (fun _ => rfl)).symm
          rw [heq]
        · simp [hc]
  | m + 1, f, C => by
      let N : ℤ := Fintype.card α
      let pairCyl : α × α → CylinderIntersection (m + 1) α := fun p => C.pairCons p
      let fp : α × α → (Fin (m + 1) → α) → Bool := fun p x' =>
        xor (f (Fin.cons p.1 x')) (f (Fin.cons p.2 x'))
      -- Step 1: Single Cauchy–Schwarz step eliminating `C.cyl 0`.
      have hstep : (discSum f C.mem) ^ 2 ≤ N ^ (m + 1) * ∑ p : α × α, discSum (fp p) (pairCyl p).mem :=
        bns_single_elimination_step f C
      -- Step 2: Raise both sides to the `2 ^ m`-th power and apply `pow_two_pow_sum_le`.
      have hpow_step :
          ((discSum f C.mem) ^ 2) ^ (2 ^ m) ≤
            (N ^ (m + 1) * ∑ p : α × α, discSum (fp p) (pairCyl p).mem) ^ (2 ^ m) :=
        pow_le_pow_left₀ (sq_nonneg _) hstep (2 ^ m)
      have hjensen := pow_two_pow_sum_le (Finset.univ : Finset (α × α))
        (fun p => discSum (fp p) (pairCyl p).mem)
        (fun p _ => discSum_nonneg _ _) m
      have hcard_prod : ((Finset.univ : Finset (α × α)).card : ℤ) = N ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod]
        push_cast
        ring
      rw [hcard_prod] at hjensen
      -- Step 3: Apply the induction hypothesis to each paired `(m + 1)`-party instance.
      have hih_sum :
          ∑ p : α × α, (discSum (fp p) (pairCyl p).mem) ^ (2 ^ m) ≤
            N ^ (bnsExp m) * ∑ p : α × α, cubeSum (fp p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p _
        exact bns_iterated_cauchy_schwarz_pow (fp p) (pairCyl p)
      have hN_nonneg : 0 ≤ N := Nat.cast_nonneg _
      have hpow_exp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      calc
        (discSum f C.mem) ^ (2 ^ (m + 1))
            = ((discSum f C.mem) ^ 2) ^ (2 ^ m) := by rw [← pow_mul, hpow_exp]
        _ ≤ (N ^ (m + 1) * ∑ p : α × α, discSum (fp p) (pairCyl p).mem) ^ (2 ^ m) := hpow_step
        _ = (N ^ (m + 1)) ^ (2 ^ m) * (∑ p : α × α, discSum (fp p) (pairCyl p).mem) ^ (2 ^ m) :=
              mul_pow _ _ _
        _ ≤ (N ^ (m + 1)) ^ (2 ^ m) *
              ((N ^ 2) ^ (2 ^ m - 1) * ∑ p : α × α, (discSum (fp p) (pairCyl p).mem) ^ (2 ^ m)) :=
              mul_le_mul_of_nonneg_left hjensen (by positivity)
        _ ≤ (N ^ (m + 1)) ^ (2 ^ m) *
              ((N ^ 2) ^ (2 ^ m - 1) * (N ^ (bnsExp m) * ∑ p : α × α, cubeSum (fp p))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_left hih_sum (by positivity)
        _ = N ^ ((m + 1) * 2 ^ m + 2 * (2 ^ m - 1) + bnsExp m) *
              ∑ p : α × α, cubeSum (fp p) := by
              rw [← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        _ = N ^ (bnsExp (m + 1)) * cubeSum f := by
              rw [← bnsExp_succ m, ← cubeSum_succ f]

/-- **BNS92 Iterated Cauchy–Schwarz Lemma (Predicate Form, Clearing Denominators):**
For any cylinder intersection `C : (Fin (m + 1) → α) → Bool`:
`|α| ^ (2 * m + 1) · (discSum f C) ^ (2 ^ m) ≤ (|α| ^ (m + 1)) ^ (2 ^ m) · cubeSum f`. -/
theorem bns_iterated_cauchy_schwarz_int {m : Nat} {α : Type} [Fintype α]
    (f : (Fin (m + 1) → α) → Bool) {C : (Fin (m + 1) → α) → Bool}
    (hC : IsCylinderIntersection C) :
    (Fintype.card α : ℤ) ^ (2 * m + 1) * (discSum f C) ^ (2 ^ m) ≤
      ((Fintype.card α : ℤ) ^ (m + 1)) ^ (2 ^ m) * cubeSum f := by
  obtain ⟨CI, hCI⟩ := hC
  have hdisc_eq : discSum f C = discSum f CI.mem := by
    unfold discSum
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [hCI x]
  rw [hdisc_eq]
  have h := bns_iterated_cauchy_schwarz_pow f CI
  have hN_nonneg : (0 : ℤ) ≤ (Fintype.card α : ℤ) ^ (2 * m + 1) := by positivity
  calc
    (Fintype.card α : ℤ) ^ (2 * m + 1) * (discSum f CI.mem) ^ (2 ^ m)
        ≤ (Fintype.card α : ℤ) ^ (2 * m + 1) *
            ((Fintype.card α : ℤ) ^ (bnsExp m) * cubeSum f) :=
          mul_le_mul_of_nonneg_left h hN_nonneg
    _ = (Fintype.card α : ℤ) ^ (bnsExp m + (2 * m + 1)) * cubeSum f := by
          rw [← mul_assoc, ← pow_add, Nat.add_comm]
    _ = ((Fintype.card α : ℤ) ^ (m + 1)) ^ (2 ^ m) * cubeSum f := by
          rw [bnsExp_add m, ← pow_mul]

/-- **BNS92 Iterated Cauchy–Schwarz Lemma (Normalized `ℚ` Expectation Form):**
`(discFrac f C) ^ (2 ^ m) ≤ cubeSum f / |α| ^ (2 * m + 1)`. -/
theorem bns_iterated_cauchy_schwarz_rat {m : Nat} {α : Type} [Fintype α] [Nonempty α]
    (f : (Fin (m + 1) → α) → Bool) {C : (Fin (m + 1) → α) → Bool}
    (hC : IsCylinderIntersection C) :
    (discFrac f C) ^ (2 ^ m) ≤ (cubeSum f : ℚ) / ((Fintype.card α : ℚ) ^ (2 * m + 1)) := by
  unfold discFrac
  rw [div_pow]
  have hN_pos : (0 : ℚ) < (Fintype.card α : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hd1 : (0 : ℚ) < ((Fintype.card α : ℚ) ^ (m + 1)) ^ (2 ^ m) := by positivity
  have hd2 : (0 : ℚ) < (Fintype.card α : ℚ) ^ (2 * m + 1) := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hint := bns_iterated_cauchy_schwarz_int f hC
  have hq :
      (Fintype.card α : ℚ) ^ (2 * m + 1) * (discSum f C : ℚ) ^ (2 ^ m) ≤
        ((Fintype.card α : ℚ) ^ (m + 1)) ^ (2 ^ m) * (cubeSum f : ℚ) := by
    exact_mod_cast hint
  linarith

/-- **BNS92 Iterated Cauchy–Schwarz Lemma (Coarse `(|α| ^ (m + 1)) ^ (2 ^ m - 1)` Form):**
Weakening `bnsExp m = (m + 1) * 2 ^ m - (2 * m + 1)` to `(m + 1) * (2 ^ m - 1)` yields
`(discSum f C) ^ (2 ^ m) ≤ (|α| ^ (m + 1)) ^ (2 ^ m - 1) · cubeSum f`. -/
theorem bns_iterated_cauchy_schwarz_coarse {m : Nat} {α : Type} [Fintype α] [Nonempty α]
    (f : (Fin (m + 1) → α) → Bool) {C : (Fin (m + 1) → α) → Bool}
    (hC : IsCylinderIntersection C) :
    (discSum f C) ^ (2 ^ m) ≤
      ((Fintype.card α : ℤ) ^ (m + 1)) ^ (2 ^ m - 1) * cubeSum f := by
  obtain ⟨CI, hCI⟩ := hC
  have hdisc_eq : discSum f C = discSum f CI.mem := by
    unfold discSum
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [hCI x]
  rw [hdisc_eq]
  have h := bns_iterated_cauchy_schwarz_pow f CI
  have hexp : bnsExp m ≤ (m + 1) * (2 ^ m - 1) := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hmul : (m + 1) * (2 ^ m - 1) + (m + 1) = (m + 1) * 2 ^ m := by
      calc
        (m + 1) * (2 ^ m - 1) + (m + 1) = (m + 1) * ((2 ^ m - 1) + 1) := by ring
        _ = (m + 1) * 2 ^ m := by rw [Nat.sub_add_cancel hpos]
    have hadd := bnsExp_add m
    omega
  have hN1 : (1 : ℤ) ≤ (Fintype.card α : ℤ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hpow : (Fintype.card α : ℤ) ^ (bnsExp m) ≤ (Fintype.card α : ℤ) ^ ((m + 1) * (2 ^ m - 1)) :=
    pow_le_pow_right₀ hN1 hexp
  rw [← pow_mul]
  exact le_trans h (mul_le_mul_of_nonneg_right hpow (cubeSum_nonneg f))

/-- **BNS92 Protocol-to-Cube-Norm Lower Bound:**
Combining the NOF Discrepancy Method with the BNS92 Iterated Cauchy–Schwarz Lemma bounds any
`k = m + 1`-party NOF protocol's correlation directly by `cubeSum f`:
`|α| ^ (2 * m + 1) · |corrSum π f| ^ (2 ^ m) ≤ (2 ^ π.cost · |α| ^ (m + 1)) ^ (2 ^ m) · cubeSum f`. -/
theorem nof_corr_pow_le_cubeSum {m : Nat} {α : Type} [Fintype α]
    (π : NOFProtocol (m + 1) α) (f : (Fin (m + 1) → α) → Bool) :
    (Fintype.card α : ℤ) ^ (2 * m + 1) * |corrSum π f| ^ (2 ^ m) ≤
      ((2 ^ π.cost : ℤ) * (Fintype.card α : ℤ) ^ (m + 1)) ^ (2 ^ m) * cubeSum f := by
  have hmax : (Fintype.card α : ℤ) ^ (2 * m + 1) * (maxCylDiscSum f) ^ (2 ^ m) ≤
      ((Fintype.card α : ℤ) ^ (m + 1)) ^ (2 ^ m) * cubeSum f := by
    classical
    unfold maxCylDiscSum
    let S := (Finset.univ : Finset ((Fin (m + 1) → α) → Bool)).filter IsCylinderIntersection
    have hne : S.Nonempty :=
      ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCylinderIntersection_true _ _⟩⟩
    obtain ⟨C, hCS, hCeq⟩ := Finset.exists_mem_eq_sup' hne (fun P => discSum f P)
    rw [hCeq]
    exact bns_iterated_cauchy_schwarz_int f (Finset.mem_filter.mp hCS).2
  have hcorr := abs_corrSum_le_two_pow_cost_mul π f (maxCylDiscSum f) (maxCylDiscSum_nonneg f)
    (fun C hC => discSum_le_maxCylDiscSum f hC)
  have hpow : |corrSum π f| ^ (2 ^ m) ≤ ((2 ^ π.cost : ℤ) * maxCylDiscSum f) ^ (2 ^ m) :=
    pow_le_pow_left₀ (abs_nonneg _) hcorr (2 ^ m)
  calc
    (Fintype.card α : ℤ) ^ (2 * m + 1) * |corrSum π f| ^ (2 ^ m)
        ≤ (Fintype.card α : ℤ) ^ (2 * m + 1) *
            ((2 ^ π.cost : ℤ) * maxCylDiscSum f) ^ (2 ^ m) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 ^ π.cost : ℤ) ^ (2 ^ m) *
          ((Fintype.card α : ℤ) ^ (2 * m + 1) * (maxCylDiscSum f) ^ (2 ^ m)) := by
          rw [mul_pow]; ring
    _ ≤ (2 ^ π.cost : ℤ) ^ (2 ^ m) *
          (((Fintype.card α : ℤ) ^ (m + 1)) ^ (2 ^ m) * cubeSum f) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = ((2 ^ π.cost : ℤ) * (Fintype.card α : ℤ) ^ (m + 1)) ^ (2 ^ m) * cubeSum f := by
          rw [mul_pow]; ring

end BNSSquaringLemma

end PNP.BNS92CylinderIntersectionsAndDiscrepancyCore
