/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# `t`-Branch Split, `t`-Dimensional Lattice, & `1`-Dimensional Knapsack Closures (Dash–Dubey, 2021)

This module formalizes the foundational cutting-plane closure definitions, upper bounds, and
rounding properties from Sanjeeb Dash and Yatharth Dubey,
*"On Polytopes with Linear Rank with respect to Generalizations of the Split Closure"*
(`arXiv:2110.04344v2 [math.OC]`, *Discrete Optimization* **51**, 2024,
`doi:10.1016/j.disopt.2023.100821`), strictly over `ℚ`, `ℤ`, and `ZMod 2` anchored to
`PNP.RationalPolyhedronBitSizeCore` (`integerPoints`, `IsRationalPolyhedron`, `integerHull`,
`IsIntegerPolyhedron`):

1. **Unit Cube, Half-Integral Vectors, & Rounding (`Section 1`):**
   - Ceiling division `ceilDiv a b = (a + b - 1) / b`, unit cube `[0, 1]^n` (`unitCube`), Boolean
     cube `{0, 1}^n` (`boolCube`), bridge `boolCube n = unitCube n ∩ integerPoints n`,
     half-integral vectors `IsHalfIntegral`, fractional support `fracSupport` (`E(x)`), and
     coordinate roundings `roundDown` (`x^{(J, 0)}`) and `roundUp` (`x^{(J, 1)}`).
2. **Cutting-Plane Closure Operators & Rank (`Section 2`):**
   - `t`-branch split closure `tSplitClosure` (`tSC`, Definition 2), `t`-dimensional lattice
     closure `tLatticeClosure` (`tLC`, Definition 3), `t`-dimensional knapsack closure
     `tKnapsackClosure` (`tKC`, Definition 8), iterated closure `iterClosure`, exact rank
     `closureRank`, dominance `tLC(P) ⊆ tSC(P)` (Equation 2), monotonicity, convexity, and
     antitonicity of iterated closures.
3. **Theorem 2 — Upper Bound `⌈n / t⌉` (`Section 3`):**
   - Proves `iterClosure (tSplitClosure t) (ceilDiv n t) P = integerHull P` and
     `iterClosure (tLatticeClosure t) (ceilDiv n t) P = integerHull P` for every convex
     `P ⊆ [0, 1]^n` and `t ≥ 1`, hence `tLC`-rank `≤ tSC`-rank `≤ ⌈n / t⌉`.
4. **Lemma 1 & Theorem 3 — `𝔽₂` Minimal-Support Selection & `t`-Rounding (`Section 4`):**
   - Proves `lemma1_f2_minimal_support` directly via finite-powerset pigeonhole over `ZMod 2`.
   - Proves `theorem3_tLatticeClosure_hasTRounding` (and `theorem3_tSplitClosure_hasTRounding`),
     incorporating the corrected parity matrix entry `Π_{ij} ≡ π^i_{k_j} (mod 2)` (rather than
     `2 π^i_{k_j} (mod 2)`) and the strict nonemptiness guard `1 ≤ |J| ≤ t` in Definition 6
     (handling `b = 0` via convexity from any single coordinate `e ∈ E(x)`).
5. **Lemma 2 & Theorem 5 — Complementary Pairs & `1`-Rounding of `1KC` (`Section 5`):**
   - Proves `lemma2_complementary_pair_bool` and `lemma2_complementary_pair_rat`.
   - Proves `theorem5_oneKnapsackClosure_hasTRounding`, treating the `d = 1` base case directly
     via the midpoint `x = (1 / 2)(x^{(j, 0)} + x^{(j, 1)})` (avoiding the non-integral `2^{d - 2}`
     expression at `d = 1`) and the `d ≥ 2` case via the hypercube-face counting argument.
-/

set_option autoImplicit false

open scoped Matrix BigOperators
open PNP.RationalPolyhedronBitSizeCore

namespace PNP.DashD21LatticeSplitClosuresCore

/-! ## Section 1: Ceiling Division, Unit Cube, Half-Integral Vectors, & Rounding -/

/-- Exact natural-number ceiling division `⌈a / b⌉ = (a + b - 1) / b` (meaningful for `b ≥ 1`). -/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- Ceiling division of `0` by any positive divisor is `0`. -/
@[simp]
theorem ceilDiv_zero_left {b : ℕ} (hb : 0 < b) : ceilDiv 0 b = 0 := by
  unfold ceilDiv
  exact Nat.div_eq_of_lt (by omega)

/-- Ceiling division by `1` is the identity. -/
@[simp]
theorem ceilDiv_one (a : ℕ) : ceilDiv a 1 = a := by
  unfold ceilDiv
  simp

/-- Exact Galois characterization of `ceilDiv`: for `b > 0`, `⌈a / b⌉ ≤ k ↔ a ≤ k * b`. -/
theorem ceilDiv_le_iff {a b k : ℕ} (hb : 0 < b) : ceilDiv a b ≤ k ↔ a ≤ k * b := by
  unfold ceilDiv
  constructor
  · intro h
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    have hmul : b * ((a + b - 1) / b) ≤ k * b := by
      rw [mul_comm k b]
      exact Nat.mul_le_mul_left b h
    omega
  · intro h
    have hle : a + b - 1 < (k + 1) * b := by
      have : (k + 1) * b = k * b + b := by ring
      omega
    have hlt : (a + b - 1) / b < k + 1 := (Nat.div_lt_iff_lt_mul hb).mpr hle
    omega

/-- Strict lower-bound characterization of `ceilDiv`: for `b > 0`, `k < ⌈a / b⌉ ↔ k * b < a`. -/
theorem lt_ceilDiv_iff {a b k : ℕ} (hb : 0 < b) : k < ceilDiv a b ↔ k * b < a := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := (ceilDiv_le_iff hb).mpr hle
    omega
  · intro h
    by_contra hle
    push Not at hle
    have := (ceilDiv_le_iff hb).mp hle
    omega

/-- `a ≤ ⌈a / b⌉ * b` whenever `b > 0`. -/
theorem le_ceilDiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ ceilDiv a b * b :=
  (ceilDiv_le_iff hb).mp le_rfl

/-- `0 < ⌈a / b⌉` whenever `0 < a` and `0 < b`. -/
theorem ceilDiv_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < ceilDiv a b :=
  (lt_ceilDiv_iff hb).mpr (by simpa using ha)

/-- The `n`-dimensional rational unit cube `[0, 1]^n ⊆ ℚ^n`. -/
def unitCube (n : ℕ) : Set (Fin n → ℚ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The `n`-dimensional rational Boolean cube `{0, 1}^n ⊆ ℚ^n`. -/
def boolCube (n : ℕ) : Set (Fin n → ℚ) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- The unit cube `[0, 1]^n` is convex over `ℚ`. -/
theorem convex_unitCube (n : ℕ) : Convex ℚ (unitCube n) := by
  intro x hx y hy a b ha hb hab i
  have hx0 := (hx i).1
  have hx1 := (hx i).2
  have hy0 := (hy i).1
  have hy1 := (hy i).2
  change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1
  constructor
  · nlinarith
  · nlinarith

/-- Every rational polyhedron `{x | A *ᵥ x ≤ b}` is convex over `ℚ`. -/
theorem isRationalPolyhedron_convex {n : ℕ} {P : Set (Fin n → ℚ)} (hP : IsRationalPolyhedron P) :
    Convex ℚ P := by
  rcases hP with ⟨m, A, b, rfl⟩
  intro x hx y hy u v hu hv huv i
  change (A *ᵥ (u • x + v • y)) i ≤ b i
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  change u * (A *ᵥ x) i + v * (A *ᵥ y) i ≤ b i
  have hxi : (A *ᵥ x) i ≤ b i := hx i
  have hyi : (A *ᵥ y) i ≤ b i := hy i
  have h1 : u * (A *ᵥ x) i ≤ u * b i := mul_le_mul_of_nonneg_left hxi hu
  have h2 : v * (A *ᵥ y) i ≤ v * b i := mul_le_mul_of_nonneg_left hyi hv
  have h3 : u * b i + v * b i = b i := by
    calc
      u * b i + v * b i = (u + v) * b i := by ring
      _ = 1 * b i := by rw [huv]
      _ = b i := one_mul _
  linarith

/-- The Boolean cube `{0, 1}^n` is contained in the unit cube `[0, 1]^n`. -/
theorem boolCube_subset_unitCube (n : ℕ) : boolCube n ⊆ unitCube n := by
  intro x hx i
  rcases hx i with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- The Boolean cube `{0, 1}^n` is exactly the intersection `[0, 1]^n ∩ ℤ^n`. -/
theorem boolCube_eq_unitCube_inter_integerPoints (n : ℕ) :
    boolCube n = unitCube n ∩ integerPoints n := by
  ext x
  constructor
  · intro hx
    refine ⟨boolCube_subset_unitCube n hx, ?_⟩
    refine ⟨fun i => if x i = 1 then 1 else 0, ?_⟩
    funext i
    rcases hx i with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨hcube, ⟨z, rfl⟩⟩ i
    have h0 : (0 : ℚ) ≤ (z i : ℚ) := (hcube i).1
    have h1 : (z i : ℚ) ≤ (1 : ℚ) := (hcube i).2
    have hz0 : (0 : ℤ) ≤ z i := by exact_mod_cast h0
    have hz1 : z i ≤ (1 : ℤ) := by exact_mod_cast h1
    have hcases : z i = 0 ∨ z i = 1 := by omega
    rcases hcases with h | h
    · left; dsimp only; exact_mod_cast h
    · right; dsimp only; exact_mod_cast h

/-- For any `P ⊆ [0, 1]^n`, `integerHull P = conv(P ∩ {0, 1}^n)`. -/
theorem integerHull_eq_convexHull_boolCube {n : ℕ} {P : Set (Fin n → ℚ)} (hP : P ⊆ unitCube n) :
    integerHull P = convexHull ℚ (P ∩ boolCube n) := by
  unfold integerHull
  congr 1
  ext x
  rw [boolCube_eq_unitCube_inter_integerPoints n]
  constructor
  · rintro ⟨hxP, hxInt⟩
    exact ⟨hxP, ⟨hP hxP, hxInt⟩⟩
  · rintro ⟨hxP, ⟨_, hxInt⟩⟩
    exact ⟨hxP, hxInt⟩

/-- For any convex set `P`, its integer hull is contained in `P`. -/
theorem integerHull_subset_of_convex {n : ℕ} {P : Set (Fin n → ℚ)} (hP : Convex ℚ P) :
    integerHull P ⊆ P :=
  convexHull_min (fun _ hx => hx.1) hP

/-- A vector `x ∈ ℚ^n` is half-integral if every coordinate lies in `{0, 1/2, 1}`. -/
def IsHalfIntegral {n : ℕ} (x : Fin n → ℚ) : Prop :=
  ∀ i : Fin n, x i = 0 ∨ x i = (1 / 2 : ℚ) ∨ x i = 1

/-- Every half-integral vector lies in `[0, 1]^n`. -/
theorem IsHalfIntegral.mem_unitCube {n : ℕ} {x : Fin n → ℚ} (hx : IsHalfIntegral x) :
    x ∈ unitCube n := by
  intro i
  rcases hx i with h | h | h <;> rw [h] <;> norm_num

/-- The all-`1/2` vector `(1/2) · 1 ∈ ℚ^n`. -/
def allHalf (n : ℕ) : Fin n → ℚ :=
  fun _ => (1 / 2 : ℚ)

/-- The all-`1/2` vector is half-integral. -/
theorem allHalf_isHalfIntegral (n : ℕ) : IsHalfIntegral (allHalf n) :=
  fun _ => Or.inr (Or.inl rfl)

/-- The fractional support `E(x) = {i ∈ Fin n | x i = 1 / 2}` of `x ∈ ℚ^n`. -/
def fracSupport {n : ℕ} (x : Fin n → ℚ) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = (1 / 2 : ℚ)

/-- Membership characterization for `fracSupport`. -/
@[simp]
theorem mem_fracSupport {n : ℕ} {x : Fin n → ℚ} {i : Fin n} :
    i ∈ fracSupport x ↔ x i = (1 / 2 : ℚ) := by
  simp [fracSupport]

/-- The fractional support of `allHalf n` is `Finset.univ`. -/
@[simp]
theorem fracSupport_allHalf (n : ℕ) : fracSupport (allHalf n) = Finset.univ := by
  ext i
  simp [allHalf]

/-- Rounding down `x^{(J, 0)}`: sets coordinates in `J` to `0` and leaves others unchanged. -/
def roundDown {n : ℕ} (x : Fin n → ℚ) (J : Finset (Fin n)) : Fin n → ℚ :=
  fun i => if i ∈ J then 0 else x i

/-- Rounding up `x^{(J, 1)}`: sets coordinates in `J` to `1` and leaves others unchanged. -/
def roundUp {n : ℕ} (x : Fin n → ℚ) (J : Finset (Fin n)) : Fin n → ℚ :=
  fun i => if i ∈ J then 1 else x i

/-- `roundDown` preserves half-integrality. -/
theorem roundDown_isHalfIntegral {n : ℕ} {x : Fin n → ℚ} (hx : IsHalfIntegral x)
    (J : Finset (Fin n)) : IsHalfIntegral (roundDown x J) := by
  intro i
  unfold roundDown
  split_ifs
  · exact Or.inl rfl
  · exact hx i

/-- `roundUp` preserves half-integrality. -/
theorem roundUp_isHalfIntegral {n : ℕ} {x : Fin n → ℚ} (hx : IsHalfIntegral x)
    (J : Finset (Fin n)) : IsHalfIntegral (roundUp x J) := by
  intro i
  unfold roundUp
  split_ifs
  · exact Or.inr (Or.inr rfl)
  · exact hx i

/-- Rounding down coordinates in `J` removes `J` from `fracSupport x`. -/
theorem fracSupport_roundDown {n : ℕ} (x : Fin n → ℚ) (J : Finset (Fin n)) :
    fracSupport (roundDown x J) = fracSupport x \ J := by
  ext i
  simp only [mem_fracSupport, Finset.mem_sdiff, roundDown]
  split_ifs with h
  · constructor
    · intro h0; norm_num at h0
    · intro h1; exact False.elim (h1.2 h)
  · simp [h]

/-- Rounding up coordinates in `J` removes `J` from `fracSupport x`. -/
theorem fracSupport_roundUp {n : ℕ} (x : Fin n → ℚ) (J : Finset (Fin n)) :
    fracSupport (roundUp x J) = fracSupport x \ J := by
  ext i
  simp only [mem_fracSupport, Finset.mem_sdiff, roundUp]
  split_ifs with h
  · constructor
    · intro h1; norm_num at h1
    · intro h2; exact False.elim (h2.2 h)
  · simp [h]

/-- Midpoint identity: if `J ⊆ fracSupport x`, then `(1/2) • x^{(J,0)} + (1/2) • x^{(J,1)} = x`. -/
theorem midpoint_roundDown_roundUp {n : ℕ} {x : Fin n → ℚ} {J : Finset (Fin n)}
    (hJ : J ⊆ fracSupport x) :
    (1 / 2 : ℚ) • roundDown x J + (1 / 2 : ℚ) • roundUp x J = x := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, roundDown, roundUp]
  by_cases hi : i ∈ J
  · have hxi : x i = (1 / 2 : ℚ) := mem_fracSupport.mp (hJ hi)
    simp [hi, hxi]
  · simp only [hi, ↓reduceIte]
    ring

/-- The midpoint of two elements of `S` lies in `convexHull ℚ S`. -/
theorem mem_convexHull_midpoint {n : ℕ} {S : Set (Fin n → ℚ)} {a b : Fin n → ℚ}
    (ha : a ∈ S) (hb : b ∈ S) :
    (1 / 2 : ℚ) • a + (1 / 2 : ℚ) • b ∈ convexHull ℚ S :=
  convex_convexHull ℚ S (subset_convexHull ℚ S ha) (subset_convexHull ℚ S hb)
    (by norm_num) (by norm_num) (by norm_num)

/-- If `P` is convex and `x^{(J, 0)}, x^{(J, 1)} ∈ P` for some `J ⊆ fracSupport x`, then `x ∈ P`. -/
theorem mem_of_roundDown_roundUp_convex {n : ℕ} {P : Set (Fin n → ℚ)} (hP : Convex ℚ P)
    {x : Fin n → ℚ} {J : Finset (Fin n)} (hJ : J ⊆ fracSupport x)
    (h0 : roundDown x J ∈ P) (h1 : roundUp x J ∈ P) : x ∈ P := by
  rw [← midpoint_roundDown_roundUp hJ]
  exact hP h0 h1 (by norm_num) (by norm_num) (by norm_num)

/-! ## Section 2: Split, Lattice, and Knapsack Closures & Closure Rank -/

/-- Integer-vector rational inner product `π · x = ∑ i, (π i : ℚ) * x i`. -/
def intDot {n : ℕ} (π : Fin n → ℤ) (x : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, (π i : ℚ) * x i

/-- Additivity of `intDot` in its rational argument. -/
theorem intDot_add {n : ℕ} (π : Fin n → ℤ) (x y : Fin n → ℚ) :
    intDot π (x + y) = intDot π x + intDot π y := by
  simp only [intDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication homogeneity of `intDot`. -/
theorem intDot_smul {n : ℕ} (π : Fin n → ℤ) (c : ℚ) (x : Fin n → ℚ) :
    intDot π (c • x) = c * intDot π x := by
  simp only [intDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `intDot` evaluated on a finite linear combination. -/
theorem intDot_sum_smul {n : ℕ} {ι : Type*} (π : Fin n → ℤ) (s : Finset ι)
    (w : ι → ℚ) (y : ι → Fin n → ℚ) :
    intDot π (∑ j ∈ s, w j • y j) = ∑ j ∈ s, w j * intDot π (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intDot]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, intDot_add, intDot_smul, ih, Finset.sum_insert ha]

/-- A rational number `q` is integral if `q = (z : ℚ)` for some `z : ℤ`. -/
def IsIntVal (q : ℚ) : Prop :=
  ∃ z : ℤ, q = (z : ℚ)

/-- On any integer point `x ∈ ℤ^n`, `intDot π x` is an integer. -/
theorem isIntVal_intDot_of_mem_integerPoints {n : ℕ} (π : Fin n → ℤ) {x : Fin n → ℚ}
    (hx : x ∈ integerPoints n) : IsIntVal (intDot π x) := by
  rcases hx with ⟨z, rfl⟩
  refine ⟨∑ i : Fin n, π i * z i, ?_⟩
  simp [intDot]

/-- Every integer value `q` satisfies either `q ≤ d` or `d + 1 ≤ q` for every `d : ℤ`. -/
theorem isIntVal_le_or_ge_succ {q : ℚ} (hq : IsIntVal q) (d : ℤ) :
    q ≤ (d : ℚ) ∨ ((d + 1 : ℤ) : ℚ) ≤ q := by
  rcases hq with ⟨z, rfl⟩
  by_cases h : z ≤ d
  · left; exact_mod_cast h
  · right
    have h' : d + 1 ≤ z := by omega
    exact_mod_cast h'

/-- Single `t`-branch split disjunction applied to `P` (Dash–Dubey Definition 2). -/
def splitDisjunction {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ))
    (π : Fin t → Fin n → ℤ) (π₀ : Fin t → ℤ) : Set (Fin n → ℚ) :=
  convexHull ℚ
    {x ∈ P | ∀ j : Fin t, intDot (π j) x ≤ (π₀ j : ℚ) ∨ ((π₀ j + 1 : ℤ) : ℚ) ≤ intDot (π j) x}

/-- The `t`-branch split closure `tSC(P)` (Dash–Dubey Definition 2). -/
def tSplitClosure {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  ⋂ (π : Fin t → Fin n → ℤ) (π₀ : Fin t → ℤ), splitDisjunction t P π π₀

/-- The ordinary split closure `SC(P) = 1SC(P)`. -/
abbrev splitClosure {n : ℕ} (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  tSplitClosure 1 P

/-- Single `t`-dimensional lattice disjunction applied to `P` (Dash–Dubey Definition 3). -/
def latticeDisjunction {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ))
    (π : Fin t → Fin n → ℤ) : Set (Fin n → ℚ) :=
  convexHull ℚ {x ∈ P | ∀ j : Fin t, IsIntVal (intDot (π j) x)}

/-- The `t`-dimensional lattice closure `tLC(P)` (Dash–Dubey Definition 3). -/
def tLatticeClosure {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  ⋂ (π : Fin t → Fin n → ℤ), latticeDisjunction t P π

/-- Predicate stating that `(π, π₀) ∈ ℤ^n × ℤ` is a valid linear inequality for `P`. -/
def IsValidIntIneq {n : ℕ} (P : Set (Fin n → ℚ)) (π : Fin n → ℤ) (π₀ : ℤ) : Prop :=
  ∀ x ∈ P, intDot π x ≤ (π₀ : ℚ)

/-- The `t`-dimensional knapsack closure `tKC(P)` (Dash–Dubey Definition 8). -/
def tKnapsackClosure {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  ⋂ (π : Fin t → Fin n → ℤ) (π₀ : Fin t → ℤ) (_ : ∀ j : Fin t, IsValidIntIneq P (π j) (π₀ j)),
    convexHull ℚ {x ∈ boolCube n | ∀ j : Fin t, intDot (π j) x ≤ (π₀ j : ℚ)}

/-- The `1`-dimensional knapsack closure `1KC(P)`. -/
abbrev oneKnapsackClosure {n : ℕ} (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  tKnapsackClosure 1 P

/-- `k`-fold iteration `𝒞^k(P)` of a closure operator `𝒞`. -/
def iterClosure {n : ℕ} (C : Set (Fin n → ℚ) → Set (Fin n → ℚ)) :
    ℕ → Set (Fin n → ℚ) → Set (Fin n → ℚ)
  | 0, P => P
  | k + 1, P => C (iterClosure C k P)

/-- Exact rank of `P` with respect to closure operator `C`: least `k` with `C^k(P) = P_I`. -/
noncomputable def closureRank {n : ℕ} (C : Set (Fin n → ℚ) → Set (Fin n → ℚ))
    (P : Set (Fin n → ℚ)) : ℕ :=
  sInf {k : ℕ | iterClosure C k P = integerHull P}

/-- **Equation (2):** `tLC(P) ⊆ tSC(P)` for every `t` and every `P ⊆ ℚ^n`. -/
theorem tLatticeClosure_subset_tSplitClosure {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ)) :
    tLatticeClosure t P ⊆ tSplitClosure t P := by
  intro x hx
  simp only [tSplitClosure, Set.mem_iInter]
  intro π π₀
  have hxL : x ∈ latticeDisjunction t P π :=
    (Set.mem_iInter.mp hx) π
  refine convexHull_mono ?_ hxL
  rintro y ⟨hyP, hyInt⟩
  exact ⟨hyP, fun j => isIntVal_le_or_ge_succ (hyInt j) (π₀ j)⟩

/-- Monotonicity of `tSplitClosure t`. -/
theorem tSplitClosure_mono {n : ℕ} (t : ℕ) {P Q : Set (Fin n → ℚ)} (h : P ⊆ Q) :
    tSplitClosure t P ⊆ tSplitClosure t Q := by
  intro x hx
  simp only [tSplitClosure, Set.mem_iInter] at hx ⊢
  intro π π₀
  refine convexHull_mono ?_ (hx π π₀)
  rintro y ⟨hyP, hyS⟩
  exact ⟨h hyP, hyS⟩

/-- Monotonicity of `tLatticeClosure t`. -/
theorem tLatticeClosure_mono {n : ℕ} (t : ℕ) {P Q : Set (Fin n → ℚ)} (h : P ⊆ Q) :
    tLatticeClosure t P ⊆ tLatticeClosure t Q := by
  intro x hx
  simp only [tLatticeClosure, Set.mem_iInter] at hx ⊢
  intro π
  refine convexHull_mono ?_ (hx π)
  rintro y ⟨hyP, hyL⟩
  exact ⟨h hyP, hyL⟩

/-- Monotonicity of `tKnapsackClosure t`. -/
theorem tKnapsackClosure_mono {n : ℕ} (t : ℕ) {P Q : Set (Fin n → ℚ)} (h : P ⊆ Q) :
    tKnapsackClosure t P ⊆ tKnapsackClosure t Q := by
  intro x hx
  simp only [tKnapsackClosure, Set.mem_iInter] at hx ⊢
  intro π π₀ hvalid
  exact hx π π₀ (fun j y hyP => hvalid j y (h hyP))

/-- Iterated monotonicity of any monotone closure operator `C`. -/
theorem iterClosure_mono {n : ℕ} {C : Set (Fin n → ℚ) → Set (Fin n → ℚ)}
    (hmono : ∀ {A B}, A ⊆ B → C A ⊆ C B) (k : ℕ) {P Q : Set (Fin n → ℚ)} (h : P ⊆ Q) :
    iterClosure C k P ⊆ iterClosure C k Q := by
  induction k with
  | zero => exact h
  | succ k ih => exact hmono ih

/-- Iterated Equation (2): `tLC^k(P) ⊆ tSC^k(P)` for every `k`. -/
theorem iterClosure_tLatticeClosure_subset_tSplitClosure {n : ℕ} (t k : ℕ)
    (P : Set (Fin n → ℚ)) :
    iterClosure (tLatticeClosure t) k P ⊆ iterClosure (tSplitClosure t) k P := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
      exact Set.Subset.trans
        (tLatticeClosure_subset_tSplitClosure t (iterClosure (tLatticeClosure t) k P))
        (tSplitClosure_mono t ih)

/-- `tSplitClosure t P` is always convex over `ℚ`. -/
theorem convex_tSplitClosure {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ)) :
    Convex ℚ (tSplitClosure t P) := by
  refine convex_iInter fun π => convex_iInter fun π₀ => ?_
  exact convex_convexHull ℚ _

/-- `tLatticeClosure t P` is always convex over `ℚ`. -/
theorem convex_tLatticeClosure {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ)) :
    Convex ℚ (tLatticeClosure t P) := by
  refine convex_iInter fun π => ?_
  exact convex_convexHull ℚ _

/-- `tKnapsackClosure t P` is always convex over `ℚ`. -/
theorem convex_tKnapsackClosure {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ)) :
    Convex ℚ (tKnapsackClosure t P) := by
  refine convex_iInter fun π => convex_iInter fun π₀ => convex_iInter fun _ => ?_
  exact convex_convexHull ℚ _

/-- `tSplitClosure t P ⊆ P` whenever `P` is convex. -/
theorem tSplitClosure_subset_self {n : ℕ} (t : ℕ) {P : Set (Fin n → ℚ)} (hP : Convex ℚ P) :
    tSplitClosure t P ⊆ P := by
  intro x hx
  have hx0 : x ∈ splitDisjunction t P (fun _ _ => 0) (fun _ => 0) :=
    (Set.mem_iInter.mp ((Set.mem_iInter.mp hx) (fun _ _ => 0))) (fun _ => 0)
  exact convexHull_min (fun _ hy => hy.1) hP hx0

/-- `tLatticeClosure t P ⊆ P` whenever `P` is convex. -/
theorem tLatticeClosure_subset_self {n : ℕ} (t : ℕ) {P : Set (Fin n → ℚ)} (hP : Convex ℚ P) :
    tLatticeClosure t P ⊆ P :=
  Set.Subset.trans (tLatticeClosure_subset_tSplitClosure t P) (tSplitClosure_subset_self t hP)

/-- Every `t`-dimensional knapsack closure is contained in the unit cube `[0, 1]^n`. -/
theorem tKnapsackClosure_subset_unitCube {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ)) :
    tKnapsackClosure t P ⊆ unitCube n := by
  intro x hx
  have hvalid0 : ∀ j : Fin t, IsValidIntIneq P (fun _ => 0) 0 := by
    intro j y _
    simp [intDot]
  have hx0 : x ∈ convexHull ℚ {y ∈ boolCube n | ∀ j : Fin t, intDot (fun _ => 0) y ≤ (0 : ℚ)} := by
    have := (Set.mem_iInter.mp hx) (fun _ _ => 0)
    have := (Set.mem_iInter.mp this) (fun _ => 0)
    exact (Set.mem_iInter.mp this) hvalid0
  exact convexHull_min (fun y hy => boolCube_subset_unitCube n hy.1) (convex_unitCube n) hx0

/-- Any halfspace `{x | intDot π x ≤ π₀}` is convex over `ℚ`. -/
theorem convex_intHalfspace {n : ℕ} (π : Fin n → ℤ) (π₀ : ℤ) :
    Convex ℚ {x : Fin n → ℚ | intDot π x ≤ (π₀ : ℚ)} := by
  intro x hx y hy a b ha hb hab
  change intDot π (a • x + b • y) ≤ (π₀ : ℚ)
  rw [intDot_add, intDot_smul, intDot_smul]
  have hx' : intDot π x ≤ (π₀ : ℚ) := hx
  have hy' : intDot π y ≤ (π₀ : ℚ) := hy
  have h1 : a * intDot π x ≤ a * (π₀ : ℚ) := mul_le_mul_of_nonneg_left hx' ha
  have h2 : b * intDot π y ≤ b * (π₀ : ℚ) := mul_le_mul_of_nonneg_left hy' hb
  have h3 : a * (π₀ : ℚ) + b * (π₀ : ℚ) = (π₀ : ℚ) := by
    calc
      a * (π₀ : ℚ) + b * (π₀ : ℚ) = (a + b) * (π₀ : ℚ) := by ring
      _ = 1 * (π₀ : ℚ) := by rw [hab]
      _ = (π₀ : ℚ) := one_mul _
  linarith

/-- Every valid integer inequality for `P` remains valid for `tKnapsackClosure t P` (`t ≥ 1`). -/
theorem isValidIntIneq_of_tKnapsackClosure {n : ℕ} {t : ℕ} (ht : 1 ≤ t) {P : Set (Fin n → ℚ)}
    {π : Fin n → ℤ} {π₀ : ℤ} (hvalid : IsValidIntIneq P π π₀) :
    IsValidIntIneq (tKnapsackClosure t P) π π₀ := by
  intro x hx
  have hx' : x ∈ convexHull ℚ {y ∈ boolCube n | ∀ j : Fin t, intDot π y ≤ (π₀ : ℚ)} := by
    have := (Set.mem_iInter.mp hx) (fun _ => π)
    have := (Set.mem_iInter.mp this) (fun _ => π₀)
    exact (Set.mem_iInter.mp this) (fun _ => hvalid)
  have hsub : {y ∈ boolCube n | ∀ j : Fin t, intDot π y ≤ (π₀ : ℚ)} ⊆
      {y | intDot π y ≤ (π₀ : ℚ)} :=
    fun y hy => hy.2 ⟨0, by omega⟩
  exact convexHull_min hsub (convex_intHalfspace π π₀) hx'

/-- Clearing positive denominators of a rational row yields an equivalent integer inequality. -/
theorem exists_int_scaling_row {n : ℕ} (a : Fin n → ℚ) (c : ℚ) :
    ∃ (D : ℕ) (π : Fin n → ℤ) (π₀ : ℤ),
      0 < D ∧
      (∀ i, (π i : ℚ) = (D : ℚ) * a i) ∧
      (π₀ : ℚ) = (D : ℚ) * c := by
  let D : ℕ := c.den * ∏ i : Fin n, (a i).den
  have hDpos : 0 < D := Nat.mul_pos c.den_pos (Finset.prod_pos fun i _ => (a i).den_pos)
  let π₀ : ℤ := c.num * ((∏ i : Fin n, (a i).den : ℕ) : ℤ)
  have hπ₀ : (π₀ : ℚ) = (D : ℚ) * c := by
    have hc : (c.den : ℚ) * c = (c.num : ℚ) := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num c
    dsimp only [π₀, D]
    push_cast
    calc
      (c.num : ℚ) * (∏ i : Fin n, ((a i).den : ℚ))
          = ((c.den : ℚ) * c) * (∏ i : Fin n, ((a i).den : ℚ)) := by rw [hc]
      _ = (c.den : ℚ) * (∏ i : Fin n, ((a i).den : ℚ)) * c := by ring
  let π : Fin n → ℤ := fun i =>
    (a i).num * ((c.den * ∏ j ∈ Finset.univ.erase i, (a j).den : ℕ) : ℤ)
  have hπ : ∀ i : Fin n, (π i : ℚ) = (D : ℚ) * a i := by
    intro i
    have hai : ((a i).den : ℚ) * a i = ((a i).num : ℚ) := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num (a i)
    have hprod : ∏ j : Fin n, ((a j).den : ℚ) =
        ((a i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((a j).den : ℚ) :=
      (Finset.mul_prod_erase Finset.univ (fun j => ((a j).den : ℚ)) (Finset.mem_univ i)).symm
    dsimp only [π, D]
    push_cast
    rw [hprod]
    calc
      ((a i).num : ℚ) * ((c.den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((a j).den : ℚ))
          = (((a i).den : ℚ) * a i) *
              ((c.den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((a j).den : ℚ)) := by rw [hai]
      _ = (c.den : ℚ) * (((a i).den : ℚ) *
              ∏ j ∈ Finset.univ.erase i, ((a j).den : ℚ)) * a i := by ring
  exact ⟨D, π, π₀, hDpos, hπ, hπ₀⟩

/-- For any rational polyhedron `P` and `t ≥ 1`, `tKC(P) ⊆ P`. -/
theorem tKnapsackClosure_subset_self_of_isRationalPolyhedron {n : ℕ} {t : ℕ} (ht : 1 ≤ t)
    {P : Set (Fin n → ℚ)} (hP : IsRationalPolyhedron P) :
    tKnapsackClosure t P ⊆ P := by
  rcases hP with ⟨m, A, b, rfl⟩
  intro x hx i
  obtain ⟨D, π, π₀, hDpos, hπ, hπ₀⟩ := exists_int_scaling_row (A i) (b i)
  have hDposQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hDpos
  have hvalid : IsValidIntIneq {y | A *ᵥ y ≤ b} π π₀ := by
    intro y hy
    have hyi : (A *ᵥ y) i ≤ b i := hy i
    have hdot : intDot π y = (D : ℚ) * (A *ᵥ y) i := by
      simp only [intDot, hπ, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hdot, hπ₀]
    exact mul_le_mul_of_nonneg_left hyi hDposQ.le
  have hvalidK := isValidIntIneq_of_tKnapsackClosure ht hvalid x hx
  have hdotx : intDot π x = (D : ℚ) * (A *ᵥ x) i := by
    simp only [intDot, hπ, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdotx, hπ₀] at hvalidK
  exact le_of_mul_le_mul_left hvalidK hDposQ

/-- `tKC(tKC(P)) ⊆ tKC(P)` for every `P` and `t ≥ 1`. -/
theorem tKnapsackClosure_iter_subset {n : ℕ} {t : ℕ} (ht : 1 ≤ t) (P : Set (Fin n → ℚ)) :
    tKnapsackClosure t (tKnapsackClosure t P) ⊆ tKnapsackClosure t P := by
  intro x hx
  simp only [tKnapsackClosure, Set.mem_iInter] at hx ⊢
  intro π π₀ hvalid
  exact hx π π₀ (fun j => isValidIntIneq_of_tKnapsackClosure ht (hvalid j))

/-- `integerHull P ⊆ tLatticeClosure t P` for every `P`. -/
theorem integerHull_subset_tLatticeClosure {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ)) :
    integerHull P ⊆ tLatticeClosure t P := by
  intro x hx
  simp only [tLatticeClosure, Set.mem_iInter]
  intro π
  refine convexHull_mono ?_ hx
  rintro y ⟨hyP, hyInt⟩
  exact ⟨hyP, fun j => isIntVal_intDot_of_mem_integerPoints (π j) hyInt⟩

/-- `integerHull P ⊆ tSplitClosure t P` for every `P`. -/
theorem integerHull_subset_tSplitClosure {n : ℕ} (t : ℕ) (P : Set (Fin n → ℚ)) :
    integerHull P ⊆ tSplitClosure t P :=
  Set.Subset.trans (integerHull_subset_tLatticeClosure t P)
    (tLatticeClosure_subset_tSplitClosure t P)

/-- `integerHull P ⊆ tKnapsackClosure t P` for every `P ⊆ [0, 1]^n`. -/
theorem integerHull_subset_tKnapsackClosure {n : ℕ} (t : ℕ) {P : Set (Fin n → ℚ)}
    (hP : P ⊆ unitCube n) : integerHull P ⊆ tKnapsackClosure t P := by
  rw [integerHull_eq_convexHull_boolCube hP]
  intro x hx
  simp only [tKnapsackClosure, Set.mem_iInter]
  intro π π₀ hvalid
  refine convexHull_mono ?_ hx
  rintro y ⟨hyP, hyBool⟩
  exact ⟨hyBool, fun j => hvalid j y hyP⟩

/-- Iterated convexity and unit-cube containment for `tSplitClosure`. -/
theorem iterClosure_tSplitClosure_props {n : ℕ} (t : ℕ) {P : Set (Fin n → ℚ)}
    (hPsub : P ⊆ unitCube n) (hPconv : Convex ℚ P) (k : ℕ) :
    Convex ℚ (iterClosure (tSplitClosure t) k P) ∧
    iterClosure (tSplitClosure t) k P ⊆ P ∧
    iterClosure (tSplitClosure t) k P ⊆ unitCube n ∧
    integerHull P ⊆ iterClosure (tSplitClosure t) k P := by
  induction k with
  | zero =>
      exact ⟨hPconv, Set.Subset.rfl, hPsub, integerHull_subset_of_convex hPconv⟩
  | succ k ih =>
      rcases ih with ⟨hconv, hsubP, hsubC, hint⟩
      have hconv' : Convex ℚ (tSplitClosure t (iterClosure (tSplitClosure t) k P)) :=
        convex_tSplitClosure t _
      have hstep : tSplitClosure t (iterClosure (tSplitClosure t) k P) ⊆
          iterClosure (tSplitClosure t) k P :=
        tSplitClosure_subset_self t hconv
      have hint' : integerHull P ⊆ tSplitClosure t (iterClosure (tSplitClosure t) k P) := by
        refine Set.Subset.trans ?_ (integerHull_subset_tSplitClosure t _)
        exact convexHull_mono (fun y hy => ⟨hint (subset_convexHull ℚ _ hy), hy.2⟩)
      exact ⟨hconv', Set.Subset.trans hstep hsubP, Set.Subset.trans hstep hsubC, hint'⟩

/-- Iterated convexity and unit-cube containment for `tLatticeClosure`. -/
theorem iterClosure_tLatticeClosure_props {n : ℕ} (t : ℕ) {P : Set (Fin n → ℚ)}
    (hPsub : P ⊆ unitCube n) (hPconv : Convex ℚ P) (k : ℕ) :
    Convex ℚ (iterClosure (tLatticeClosure t) k P) ∧
    iterClosure (tLatticeClosure t) k P ⊆ P ∧
    iterClosure (tLatticeClosure t) k P ⊆ unitCube n ∧
    integerHull P ⊆ iterClosure (tLatticeClosure t) k P := by
  induction k with
  | zero =>
      exact ⟨hPconv, Set.Subset.rfl, hPsub, integerHull_subset_of_convex hPconv⟩
  | succ k ih =>
      rcases ih with ⟨hconv, hsubP, hsubC, hint⟩
      have hconv' : Convex ℚ (tLatticeClosure t (iterClosure (tLatticeClosure t) k P)) :=
        convex_tLatticeClosure t _
      have hstep : tLatticeClosure t (iterClosure (tLatticeClosure t) k P) ⊆
          iterClosure (tLatticeClosure t) k P :=
        tLatticeClosure_subset_self t hconv
      have hint' : integerHull P ⊆ tLatticeClosure t (iterClosure (tLatticeClosure t) k P) := by
        refine Set.Subset.trans ?_ (integerHull_subset_tLatticeClosure t _)
        exact convexHull_mono (fun y hy => ⟨hint (subset_convexHull ℚ _ hy), hy.2⟩)
      exact ⟨hconv', Set.Subset.trans hstep hsubP, Set.Subset.trans hstep hsubC, hint'⟩

/-- Iterated properties of `tKnapsackClosure` on rational polyhedra in `[0, 1]^n`. -/
theorem iterClosure_tKnapsackClosure_props {n : ℕ} {t : ℕ} (ht : 1 ≤ t) {P : Set (Fin n → ℚ)}
    (hPsub : P ⊆ unitCube n) (hPrat : IsRationalPolyhedron P) (k : ℕ) :
    Convex ℚ (iterClosure (tKnapsackClosure t) k P) ∧
    iterClosure (tKnapsackClosure t) k P ⊆ P ∧
    iterClosure (tKnapsackClosure t) k P ⊆ unitCube n ∧
    integerHull P ⊆ iterClosure (tKnapsackClosure t) k P ∧
    iterClosure (tKnapsackClosure t) (k + 1) P ⊆ iterClosure (tKnapsackClosure t) k P := by
  have hPconv : Convex ℚ P := isRationalPolyhedron_convex hPrat
  induction k with
  | zero =>
      refine ⟨hPconv, Set.Subset.rfl, hPsub, integerHull_subset_of_convex hPconv, ?_⟩
      exact tKnapsackClosure_subset_self_of_isRationalPolyhedron ht hPrat
  | succ k ih =>
      rcases ih with ⟨_, hsubP, _, hint, hstep⟩
      have hconv' : Convex ℚ (tKnapsackClosure t (iterClosure (tKnapsackClosure t) k P)) :=
        convex_tKnapsackClosure t _
      have hsubP' : iterClosure (tKnapsackClosure t) (k + 1) P ⊆ P :=
        Set.Subset.trans hstep hsubP
      have hsubC' : iterClosure (tKnapsackClosure t) (k + 1) P ⊆ unitCube n :=
        tKnapsackClosure_subset_unitCube t _
      have hint' : integerHull P ⊆ iterClosure (tKnapsackClosure t) (k + 1) P := by
        refine Set.Subset.trans ?_ (integerHull_subset_tKnapsackClosure t
          (Set.Subset.trans hsubP hPsub))
        exact convexHull_mono (fun y hy => ⟨hint (subset_convexHull ℚ _ hy), hy.2⟩)
      have hstep' : iterClosure (tKnapsackClosure t) (k + 2) P ⊆
          iterClosure (tKnapsackClosure t) (k + 1) P :=
        tKnapsackClosure_iter_subset ht _
      exact ⟨hconv', hsubP', hsubC', hint', hstep'⟩

/-- Antitonicity of `iterClosure C` from single-step contraction `C^{k+1}(P) ⊆ C^k(P)`. -/
theorem iterClosure_antitone {n : ℕ} {C : Set (Fin n → ℚ) → Set (Fin n → ℚ)}
    {P : Set (Fin n → ℚ)} (hstep : ∀ k, iterClosure C (k + 1) P ⊆ iterClosure C k P)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    iterClosure C k₂ P ⊆ iterClosure C k₁ P := by
  induction hk with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact Set.Subset.trans (hstep m) ih

/-- Single-step contraction for `tSplitClosure` on convex `P`. -/
theorem iterClosure_tSplitClosure_step {n : ℕ} (t : ℕ) {P : Set (Fin n → ℚ)}
    (hPsub : P ⊆ unitCube n) (hPconv : Convex ℚ P) (k : ℕ) :
    iterClosure (tSplitClosure t) (k + 1) P ⊆ iterClosure (tSplitClosure t) k P :=
  tSplitClosure_subset_self t (iterClosure_tSplitClosure_props t hPsub hPconv k).1

/-- Single-step contraction for `tLatticeClosure` on convex `P`. -/
theorem iterClosure_tLatticeClosure_step {n : ℕ} (t : ℕ) {P : Set (Fin n → ℚ)}
    (hPsub : P ⊆ unitCube n) (hPconv : Convex ℚ P) (k : ℕ) :
    iterClosure (tLatticeClosure t) (k + 1) P ⊆ iterClosure (tLatticeClosure t) k P :=
  tLatticeClosure_subset_self t (iterClosure_tLatticeClosure_props t hPsub hPconv k).1

/-- Upper bound on `closureRank C P` from `C^k(P) = integerHull P`. -/
theorem closureRank_le_of_eq {n : ℕ} {C : Set (Fin n → ℚ) → Set (Fin n → ℚ)}
    {P : Set (Fin n → ℚ)} {k : ℕ} (heq : iterClosure C k P = integerHull P) :
    closureRank C P ≤ k :=
  Nat.sInf_le heq

/-- Lower bound on `closureRank C P` when `x ∈ C^k(P) \ integerHull P` and rank is finite. -/
theorem closureRank_ge_of_mem_iterClosure {n : ℕ} {C : Set (Fin n → ℚ) → Set (Fin n → ℚ)}
    {P : Set (Fin n → ℚ)}
    (hstep : ∀ r, iterClosure C (r + 1) P ⊆ iterClosure C r P)
    {k : ℕ} {x : Fin n → ℚ} (hx : x ∈ iterClosure C k P) (hxnot : x ∉ integerHull P)
    (hfin : ∃ m, iterClosure C m P = integerHull P) :
    k + 1 ≤ closureRank C P := by
  have hmem : iterClosure C (closureRank C P) P = integerHull P := Nat.sInf_mem hfin
  by_contra hlt
  push Not at hlt
  have hle : closureRank C P ≤ k := by omega
  have hx' : x ∈ iterClosure C (closureRank C P) P :=
    iterClosure_antitone hstep hle hx
  rw [hmem] at hx'
  exact hxnot hx'

/-- Exact rank equality when `C^k(P) = integerHull P` and `x ∈ C^{k-1}(P) \ integerHull P`. -/
theorem closureRank_eq_of_bounds {n : ℕ} {C : Set (Fin n → ℚ) → Set (Fin n → ℚ)}
    {P : Set (Fin n → ℚ)}
    (hstep : ∀ r, iterClosure C (r + 1) P ⊆ iterClosure C r P)
    {k : ℕ} (hk : 1 ≤ k)
    (heq : iterClosure C k P = integerHull P)
    {x : Fin n → ℚ} (hx : x ∈ iterClosure C (k - 1) P) (hxnot : x ∉ integerHull P) :
    closureRank C P = k := by
  have hle : closureRank C P ≤ k := closureRank_le_of_eq heq
  have hge : (k - 1) + 1 ≤ closureRank C P :=
    closureRank_ge_of_mem_iterClosure hstep hx hxnot ⟨k, heq⟩
  omega

/-- Because `tLC(P) ⊆ tSC(P)`, the `tLC`-rank is at most the `tSC`-rank for convex `P ⊆ [0, 1]^n`. -/
theorem closureRank_tLatticeClosure_le_tSplitClosure {n : ℕ} (t : ℕ) {P : Set (Fin n → ℚ)}
    (hPsub : P ⊆ unitCube n) (hPconv : Convex ℚ P)
    (hfin : ∃ m, iterClosure (tSplitClosure t) m P = integerHull P) :
    closureRank (tLatticeClosure t) P ≤ closureRank (tSplitClosure t) P := by
  have hS : iterClosure (tSplitClosure t) (closureRank (tSplitClosure t) P) P = integerHull P :=
    Nat.sInf_mem hfin
  have hL : iterClosure (tLatticeClosure t) (closureRank (tSplitClosure t) P) P = integerHull P := by
    refine Set.Subset.antisymm ?_
      (iterClosure_tLatticeClosure_props t hPsub hPconv _).2.2.2
    rw [← hS]
    exact iterClosure_tLatticeClosure_subset_tSplitClosure t _ P
  exact closureRank_le_of_eq hL

/-! ## Section 3: Theorem 2 — Upper Bound `⌈n / t⌉` for `tSC` and `tLC` on `[0, 1]^n` -/

/-- Extreme-coordinate inheritance in `[0, 1]^n`: if `S ⊆ [0, 1]^n` and `x ∈ conv(S)` has
`0/1` coordinates on a subset `B`, then every point in a positive-weight convex combination for `x`
also has `0/1` coordinates on `B`, so `x ∈ conv({y ∈ S | ∀ i ∈ B, y i ∈ {0, 1}})`. -/
theorem convexHull_unitCube_extreme_coords {n : ℕ} {S : Set (Fin n → ℚ)} (hS : S ⊆ unitCube n)
    {B : Finset (Fin n)} {x : Fin n → ℚ} (hx : x ∈ convexHull ℚ S)
    (hB : ∀ i ∈ B, x i = 0 ∨ x i = 1) :
    x ∈ convexHull ℚ {y ∈ S | ∀ i ∈ B, y i = 0 ∨ y i = 1} := by
  classical
  rw [convexHull_eq] at hx
  rcases hx with ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩
  let t' : Finset ι := t.filter fun u => 0 < w u
  have hw0' : ∀ u ∈ t', 0 ≤ w u := fun u hu => (Finset.mem_filter.mp hu).2.le
  have hw1' : ∑ u ∈ t', w u = 1 := by
    rw [← hw1]
    refine Finset.sum_subset (Finset.filter_subset _ t) fun u hu hut' => ?_
    have hle : w u ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hut' (Finset.mem_filter.mpr ⟨hu, hpos⟩)
    exact le_antisymm hle (hw0 u hu)
  have hcenter : t'.centerMass w z = t.centerMass w z := by
    rw [Finset.centerMass_eq_of_sum_1 t' z hw1', Finset.centerMass_eq_of_sum_1 t z hw1]
    refine Finset.sum_subset (Finset.filter_subset _ t) fun u hu hut' => ?_
    have hzero : w u = 0 := by
      have hle : w u ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hut' (Finset.mem_filter.mpr ⟨hu, hpos⟩)
      exact le_antisymm hle (hw0 u hu)
    simp [hzero]
  have hzS' : ∀ u ∈ t', z u ∈ {y ∈ S | ∀ i ∈ B, y i = 0 ∨ y i = 1} := by
    intro u hu
    have hut : u ∈ t := (Finset.mem_filter.mp hu).1
    have hwu : 0 < w u := (Finset.mem_filter.mp hu).2
    refine ⟨hzS u hut, fun i hi => ?_⟩
    have hcoord : (∑ v ∈ t', w v * z v i) = (t.centerMass w z) i := by
      rw [← hcenter, Finset.centerMass_eq_of_sum_1 t' z hw1']
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rcases hB i hi with h0 | h1
    · left
      have hsum0 : ∑ v ∈ t', w v * z v i = 0 := by rw [hcoord, h0]
      have hnonneg : ∀ v ∈ t', 0 ≤ w v * z v i := fun v hv =>
        mul_nonneg (hw0' v hv) (hS (hzS v (Finset.mem_filter.mp hv).1) i).1
      have hterm0 : w u * z u i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 u hu
      exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwu)
    · right
      have hsum0 : ∑ v ∈ t', w v * (1 - z v i) = 0 := by
        have hrew : ∑ v ∈ t', w v * (1 - z v i) =
            (∑ v ∈ t', w v) - (∑ v ∈ t', w v * z v i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
        rw [hrew, hw1', hcoord, h1]
        ring
      have hnonneg : ∀ v ∈ t', 0 ≤ w v * (1 - z v i) := fun v hv =>
        mul_nonneg (hw0' v hv)
          (sub_nonneg.mpr (hS (hzS v (Finset.mem_filter.mp hv).1) i).2)
      have hterm0 : w u * (1 - z u i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 u hu
      have hsub0 : 1 - z u i = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwu)
      linarith
  rw [← hcenter]
  exact Convex.centerMass_mem (convex_convexHull ℚ _) hw0' (by rw [hw1']; norm_num)
    fun u hu => subset_convexHull ℚ _ (hzS' u hu)

/-- Inductive block-fixing invariant for Theorem 2: after `k` applications of `tSC`, every point
lies in the convex hull of points in `P` that are `0/1` on the first `k * t` coordinates. -/
theorem iterClosure_tSplitClosure_subset_prefixBool {n : ℕ} (t : ℕ) {P : Set (Fin n → ℚ)}
    (hPsub : P ⊆ unitCube n) (k : ℕ) :
    iterClosure (tSplitClosure t) k P ⊆
      convexHull ℚ {y ∈ P | ∀ i : Fin n, i.val < k * t → y i = 0 ∨ y i = 1} := by
  induction k with
  | zero =>
      intro x hx
      refine subset_convexHull ℚ _ ⟨hx, fun i hi => ?_⟩
      simp at hi
  | succ k ih =>
      let S_k : Set (Fin n → ℚ) := {y ∈ P | ∀ i : Fin n, i.val < k * t → y i = 0 ∨ y i = 1}
      let S_k1 : Set (Fin n → ℚ) :=
        {y ∈ P | ∀ i : Fin n, i.val < (k + 1) * t → y i = 0 ∨ y i = 1}
      let Q : Set (Fin n → ℚ) := convexHull ℚ S_k
      have hSk_cube : S_k ⊆ unitCube n := fun y hy => hPsub hy.1
      have hQ_cube : Q ⊆ unitCube n := convexHull_min hSk_cube (convex_unitCube n)
      let π : Fin t → Fin n → ℤ := fun j i => if i.val = k * t + j.val then 1 else 0
      let π₀ : Fin t → ℤ := fun _ => 0
      have hstep1 : iterClosure (tSplitClosure t) (k + 1) P ⊆ splitDisjunction t Q π π₀ := by
        intro x hx
        have hxQ : x ∈ tSplitClosure t Q := tSplitClosure_mono t ih hx
        exact (Set.mem_iInter.mp ((Set.mem_iInter.mp hxQ) π)) π₀
      refine Set.Subset.trans hstep1 ?_
      refine convexHull_min ?_ (convex_convexHull ℚ S_k1)
      rintro x ⟨hxQ, hxDisj⟩
      let B : Finset (Fin n) := Finset.univ.filter fun i => k * t ≤ i.val ∧ i.val < (k + 1) * t
      have hxB : ∀ i ∈ B, x i = 0 ∨ x i = 1 := by
        intro i hi
        have hrange := (Finset.mem_filter.mp hi).2
        have hjlt : i.val - k * t < t := by
          have : (k + 1) * t = k * t + t := by ring
          omega
        let j : Fin t := ⟨i.val - k * t, hjlt⟩
        have hdot : intDot (π j) x = x i := by
          unfold intDot
          rw [Finset.sum_eq_single i]
          · have heq : i.val = k * t + j.val := by
              change i.val = k * t + (i.val - k * t)
              omega
            simp [π, heq]
          · intro l _ hli
            have hne : l.val ≠ k * t + j.val := by
              intro heq
              apply hli
              apply Fin.ext
              have : k * t + j.val = i.val := by
                change k * t + (i.val - k * t) = i.val
                omega
              omega
            simp [π, hne]
          · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
        have hdisj := hxDisj j
        rw [hdot] at hdisj
        have hcube := hQ_cube hxQ i
        rcases hdisj with hle0 | hge1
        · left; simp only [π₀, Int.cast_zero] at hle0; linarith [hcube.1]
        · right; simp only [π₀, zero_add, Int.cast_one] at hge1; linarith [hcube.2]
      have hxExt := convexHull_unitCube_extreme_coords hSk_cube hxQ hxB
      refine convexHull_mono ?_ hxExt
      rintro y ⟨⟨hyP, hyPre⟩, hyB⟩
      refine ⟨hyP, fun i hi => ?_⟩
      by_cases hlt : i.val < k * t
      · exact hyPre i hlt
      · exact hyB i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨by omega, hi⟩⟩)

/-- **Theorem 2 (Split Closure Form):** For every `t ≥ 1` and every convex `P ⊆ [0, 1]^n`,
`tSC^{⌈n / t⌉}(P) = integerHull P`. -/
theorem theorem2_tSplitClosure_iter_eq_integerHull {n t : ℕ} (ht : 1 ≤ t)
    {P : Set (Fin n → ℚ)} (hPsub : P ⊆ unitCube n) (hPconv : Convex ℚ P) :
    iterClosure (tSplitClosure t) (ceilDiv n t) P = integerHull P := by
  refine Set.Subset.antisymm ?_
    (iterClosure_tSplitClosure_props t hPsub hPconv (ceilDiv n t)).2.2.2
  rw [integerHull_eq_convexHull_boolCube hPsub]
  refine Set.Subset.trans (iterClosure_tSplitClosure_subset_prefixBool t hPsub (ceilDiv n t)) ?_
  refine convexHull_mono ?_
  rintro y ⟨hyP, hyBool⟩
  refine ⟨hyP, fun i => hyBool i (lt_of_lt_of_le i.isLt (le_ceilDiv_mul (by omega)))⟩

/-- **Theorem 2 (Lattice Closure Form):** For every `t ≥ 1` and every convex `P ⊆ [0, 1]^n`,
`tLC^{⌈n / t⌉}(P) = integerHull P`. -/
theorem theorem2_tLatticeClosure_iter_eq_integerHull {n t : ℕ} (ht : 1 ≤ t)
    {P : Set (Fin n → ℚ)} (hPsub : P ⊆ unitCube n) (hPconv : Convex ℚ P) :
    iterClosure (tLatticeClosure t) (ceilDiv n t) P = integerHull P := by
  refine Set.Subset.antisymm ?_
    (iterClosure_tLatticeClosure_props t hPsub hPconv (ceilDiv n t)).2.2.2
  rw [← theorem2_tSplitClosure_iter_eq_integerHull ht hPsub hPconv]
  exact iterClosure_tLatticeClosure_subset_tSplitClosure t (ceilDiv n t) P

/-- **Theorem 2 (Rank Upper Bounds):** For every `t ≥ 1` and every convex `P ⊆ [0, 1]^n`,
`tLC`-rank `≤ tSC`-rank `≤ ⌈n / t⌉`. -/
theorem theorem2_rank_le_ceilDiv {n t : ℕ} (ht : 1 ≤ t) {P : Set (Fin n → ℚ)}
    (hPsub : P ⊆ unitCube n) (hPconv : Convex ℚ P) :
    closureRank (tLatticeClosure t) P ≤ closureRank (tSplitClosure t) P ∧
    closureRank (tSplitClosure t) P ≤ ceilDiv n t := by
  have heq := theorem2_tSplitClosure_iter_eq_integerHull ht hPsub hPconv
  exact ⟨closureRank_tLatticeClosure_le_tSplitClosure t hPsub hPconv ⟨ceilDiv n t, heq⟩,
         closureRank_le_of_eq heq⟩

/-! ## Section 4: Lemma 1 & Theorem 3 — `𝔽₂` Minimal-Support Selection & `t`-Rounding -/

/-- **Repaired Definition 6 (`t`-Rounding Property):** A closure operator `C` has the `t`-rounding
property if whenever `P ⊆ [0, 1]^n` is convex, `x ∈ {0, 1/2, 1}^n` has `|E(x)| ≥ t`, and
`x^{(J, 0)}, x^{(J, 1)} ∈ P` for every `J ⊆ E(x)` with `1 ≤ |J| ≤ t`, we have `x ∈ C(P)`.
Requiring `1 ≤ |J|` rules out the vacuous `J = ∅` self-loop (`x^{(∅, 0)} = x`). -/
def HasTRounding {n : ℕ} (t : ℕ) (C : Set (Fin n → ℚ) → Set (Fin n → ℚ)) : Prop :=
  ∀ (P : Set (Fin n → ℚ)), P ⊆ unitCube n → Convex ℚ P →
    ∀ (x : Fin n → ℚ), IsHalfIntegral x → t ≤ (fracSupport x).card →
      (∀ J : Finset (Fin n), J ⊆ fracSupport x → 1 ≤ J.card → J.card ≤ t →
        roundDown x J ∈ P ∧ roundUp x J ∈ P) →
      x ∈ C P

/-- Helper: in `ZMod 2`, every element added to itself vanishes. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- Helper: summing a function over `s \ d` when `d ⊆ s` equals summing over `s` plus summing
over `d` in `ZMod 2`. -/
theorem sum_sdiff_zmod2 {α : Type*} [DecidableEq α] {s d : Finset α} (hd : d ⊆ s)
    (f : α → ZMod 2) :
    (∑ a ∈ s \ d, f a) = (∑ a ∈ s, f a) + (∑ a ∈ d, f a) := by
  have hpart := Finset.sum_sdiff hd (f := f)
  calc
    ∑ a ∈ s \ d, f a = (∑ a ∈ s \ d, f a) + ((∑ a ∈ d, f a) + (∑ a ∈ d, f a)) := by
      rw [zmod2_add_self, add_zero]
    _ = ((∑ a ∈ s \ d, f a) + ∑ a ∈ d, f a) + ∑ a ∈ d, f a := by rw [add_assoc]
    _ = (∑ a ∈ s, f a) + ∑ a ∈ d, f a := by rw [hpart]

/-- Helper: summing a function over the symmetric difference `symmDiff K₁ K₂` in `ZMod 2` equals
the sum of its sums over `K₁` and `K₂`. -/
theorem sum_symmDiff_zmod2 {α : Type*} [DecidableEq α] (K₁ K₂ : Finset α) (f : α → ZMod 2) :
    (∑ a ∈ symmDiff K₁ K₂, f a) = (∑ a ∈ K₁, f a) + (∑ a ∈ K₂, f a) := by
  have hsd : symmDiff K₁ K₂ = (K₁ \ K₂) ∪ (K₂ \ K₁) := rfl
  have hdisj : Disjoint (K₁ \ K₂) (K₂ \ K₁) :=
    Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hsd, Finset.sum_union hdisj]
  have h1 : (∑ a ∈ K₁ \ K₂, f a) + ∑ a ∈ K₁ ∩ K₂, f a = ∑ a ∈ K₁, f a := by
    have hsub : K₁ ∩ K₂ ⊆ K₁ := Finset.inter_subset_left
    have hdiff : K₁ \ (K₁ ∩ K₂) = K₁ \ K₂ := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← hdiff]
    exact Finset.sum_sdiff hsub
  have h2 : (∑ a ∈ K₂ \ K₁, f a) + ∑ a ∈ K₁ ∩ K₂, f a = ∑ a ∈ K₂, f a := by
    have hsub : K₁ ∩ K₂ ⊆ K₂ := Finset.inter_subset_right
    have hdiff : K₂ \ (K₁ ∩ K₂) = K₂ \ K₁ := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← hdiff]
    exact Finset.sum_sdiff hsub
  calc
    (∑ a ∈ K₁ \ K₂, f a) + ∑ a ∈ K₂ \ K₁, f a
        = (∑ a ∈ K₁ \ K₂, f a) + (∑ a ∈ K₂ \ K₁, f a) +
            ((∑ a ∈ K₁ ∩ K₂, f a) + (∑ a ∈ K₁ ∩ K₂, f a)) := by
          rw [zmod2_add_self, add_zero]
    _ = ((∑ a ∈ K₁ \ K₂, f a) + ∑ a ∈ K₁ ∩ K₂, f a) +
          ((∑ a ∈ K₂ \ K₁, f a) + ∑ a ∈ K₁ ∩ K₂, f a) := by ring
    _ = (∑ a ∈ K₁, f a) + ∑ a ∈ K₂, f a := by rw [h1, h2]

/-- **Lemma 1 (Subset Form over `𝔽₂`):** Given `A : Matrix (Fin t) (Fin n) (ZMod 2)` and a column
subset `S ⊆ Fin n` summing to `b`, there exists `J ⊆ S` of size `|J| ≤ t` with the same column
sum `b`. Proved constructively via finite-powerset pigeonhole on a minimum-cardinality witness. -/
theorem lemma1_f2_minimal_support {t n : ℕ} (A : Matrix (Fin t) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) (b : Fin t → ZMod 2)
    (hS : ∀ i : Fin t, ∑ j ∈ S, A i j = b i) :
    ∃ J : Finset (Fin n), J ⊆ S ∧ J.card ≤ t ∧ ∀ i : Fin t, ∑ j ∈ J, A i j = b i := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ J : Finset (Fin n), J ⊆ S ∧ J.card = k ∧ ∀ i : Fin t, ∑ j ∈ J, A i j = b i
  have hex : ∃ k, P k := ⟨S.card, S, Finset.Subset.rfl, rfl, hS⟩
  let k₀ := Nat.find hex
  obtain ⟨J, hJS, hJcard, hJsum⟩ := Nat.find_spec hex
  refine ⟨J, hJS, ?_, hJsum⟩
  by_contra hgt
  push Not at hgt
  let f : Finset (Fin n) → (Fin t → ZMod 2) := fun K i => ∑ j ∈ K, A i j
  have hmaps : Set.MapsTo f (J.powerset : Set (Finset (Fin n)))
      ((Finset.univ : Finset (Fin t → ZMod 2)) : Set (Fin t → ZMod 2)) :=
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  have hcard_lt : (Finset.univ : Finset (Fin t → ZMod 2)).card < J.powerset.card := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, Finset.card_powerset]
    exact Nat.pow_lt_pow_right (by omega) hgt
  obtain ⟨K₁, hK₁, K₂, hK₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  have hK₁J : K₁ ⊆ J := Finset.mem_powerset.mp hK₁
  have hK₂J : K₂ ⊆ J := Finset.mem_powerset.mp hK₂
  let D : Finset (Fin n) := symmDiff K₁ K₂
  have hDJ : D ⊆ J := by
    intro a ha
    rw [Finset.mem_symmDiff] at ha
    rcases ha with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hK₁J h1
    · exact hK₂J h2
  have hDne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  have hDsum : ∀ i : Fin t, ∑ j ∈ D, A i j = 0 := by
    intro i
    rw [sum_symmDiff_zmod2]
    have hi : (∑ j ∈ K₁, A i j) = ∑ j ∈ K₂, A i j := congrFun hfeq i
    rw [hi, zmod2_add_self]
  let J' : Finset (Fin n) := J \ D
  have hJ'sub : J' ⊆ S := Finset.Subset.trans Finset.sdiff_subset hJS
  have hJ'card : J'.card < k₀ := by
    dsimp only [k₀]
    rw [← hJcard, Finset.card_sdiff_of_subset hDJ]
    have hDpos : 0 < D.card := hDne.card_pos
    have hDle : D.card ≤ J.card := Finset.card_le_card hDJ
    omega
  have hJ'sum : ∀ i : Fin t, ∑ j ∈ J', A i j = b i := by
    intro i
    rw [sum_sdiff_zmod2 hDJ, hJsum i, hDsum i, add_zero]
  exact Nat.find_min hex hJ'card ⟨J', hJ'sub, rfl, hJ'sum⟩

/-- **Lemma 1 (Whole-Matrix Form over `𝔽₂`):** If `A *ᵥ 1 = b` over `ZMod 2` for a `t × n` matrix,
then some subset `J` of at most `t` columns sums to `b`. -/
theorem lemma1_f2_allOnes {t n : ℕ} (A : Matrix (Fin t) (Fin n) (ZMod 2)) (b : Fin t → ZMod 2)
    (h : ∀ i : Fin t, ∑ j : Fin n, A i j = b i) :
    ∃ J : Finset (Fin n), J.card ≤ t ∧ ∀ i : Fin t, ∑ j ∈ J, A i j = b i := by
  obtain ⟨J, _, hcard, hsum⟩ := lemma1_f2_minimal_support A Finset.univ b h
  exact ⟨J, hcard, hsum⟩

/-- Exact doubled integer representation `2 * x` for a half-integral vector `x ∈ {0, 1/2, 1}^n`. -/
def twoMulHalfInt {n : ℕ} (x : Fin n → ℚ) : Fin n → ℤ :=
  fun i => if x i = 0 then 0 else if x i = (1 / 2 : ℚ) then 1 else 2

/-- For half-integral `x`, `(twoMulHalfInt x i : ℚ) = 2 * x i`. -/
theorem twoMulHalfInt_cast_rat {n : ℕ} {x : Fin n → ℚ} (hx : IsHalfIntegral x) (i : Fin n) :
    (twoMulHalfInt x i : ℚ) = 2 * x i := by
  unfold twoMulHalfInt
  rcases hx i with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]

/-- In `ZMod 2`, `twoMulHalfInt x i` is `1` iff `i ∈ fracSupport x`. -/
theorem twoMulHalfInt_cast_zmod2 {n : ℕ} {x : Fin n → ℚ} (hx : IsHalfIntegral x) (i : Fin n) :
    (twoMulHalfInt x i : ZMod 2) = if i ∈ fracSupport x then 1 else 0 := by
  unfold twoMulHalfInt
  rcases hx i with h | h | h
  · simp [h]
  · simp [h]
  · have h2z : (2 : ZMod 2) = 0 := by decide
    simp [h, h2z]

/-- An integer cast to `ZMod 2` vanishes iff it is divisible by `2`. -/
theorem int_cast_zmod2_eq_zero_iff (z : ℤ) : (z : ZMod 2) = 0 ↔ ∃ k : ℤ, z = 2 * k := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

/-- **Parity Criterion for Half-Integral Inner Products:** For half-integral `x` and `π ∈ ℤ^n`,
`2 * (π · x)` is an integer whose image in `ZMod 2` equals `∑ k ∈ E(x), (π k : ZMod 2)`.
In particular, `π · x ∈ ℤ` iff `∑ k ∈ E(x), (π k : ZMod 2) = 0`. -/
theorem isIntVal_intDot_halfIntegral_iff {n : ℕ} {x : Fin n → ℚ} (hx : IsHalfIntegral x)
    (π : Fin n → ℤ) :
    IsIntVal (intDot π x) ↔ ∑ k ∈ fracSupport x, (π k : ZMod 2) = 0 := by
  let Z : ℤ := ∑ k : Fin n, π k * twoMulHalfInt x k
  have h2dot : 2 * intDot π x = (Z : ℚ) := by
    simp only [intDot, Z, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [twoMulHalfInt_cast_rat hx k]
    ring
  have hZmod : (Z : ZMod 2) = ∑ k ∈ fracSupport x, (π k : ZMod 2) := by
    simp only [Z, Int.cast_sum, Int.cast_mul]
    rw [show (∑ k ∈ fracSupport x, (π k : ZMod 2)) =
        ∑ k : Fin n, if k ∈ fracSupport x then (π k : ZMod 2) else 0 by
      unfold fracSupport
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by simp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [twoMulHalfInt_cast_zmod2 hx k]
    by_cases hk : k ∈ fracSupport x <;> simp [hk]
  constructor
  · rintro ⟨m, hm⟩
    have hZeq : Z = 2 * m := by
      have hq : (Z : ℚ) = ((2 * m : ℤ) : ℚ) := by
        rw [← h2dot, hm]; push_cast; ring
      exact_mod_cast hq
    rw [← hZmod, int_cast_zmod2_eq_zero_iff]
    exact ⟨m, hZeq⟩
  · intro h0
    rw [← hZmod, int_cast_zmod2_eq_zero_iff] at h0
    rcases h0 with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hq : 2 * intDot π x = 2 * (m : ℚ) := by
      rw [h2dot, hm]; push_cast; ring
    linarith

/-- If `J ⊆ E(x)` satisfies `∑_{k ∈ J} π_k ≡ ∑_{k ∈ E(x)} π_k (mod 2)`, then BOTH
`π · x^{(J, 0)}` and `π · x^{(J, 1)}` are integers. -/
theorem isIntVal_intDot_roundDown_roundUp {n : ℕ} {x : Fin n → ℚ} (hx : IsHalfIntegral x)
    {J : Finset (Fin n)} (hJ : J ⊆ fracSupport x) (π : Fin n → ℤ)
    (hpar : ∑ k ∈ J, (π k : ZMod 2) = ∑ k ∈ fracSupport x, (π k : ZMod 2)) :
    IsIntVal (intDot π (roundDown x J)) ∧ IsIntVal (intDot π (roundUp x J)) := by
  have hsum_sdiff : ∑ k ∈ fracSupport x \ J, (π k : ZMod 2) = 0 := by
    rw [sum_sdiff_zmod2 hJ, hpar, zmod2_add_self]
  constructor
  · rw [isIntVal_intDot_halfIntegral_iff (roundDown_isHalfIntegral hx J) π,
      fracSupport_roundDown]
    exact hsum_sdiff
  · rw [isIntVal_intDot_halfIntegral_iff (roundUp_isHalfIntegral hx J) π,
      fracSupport_roundUp]
    exact hsum_sdiff

/-- **Theorem 3 (`t`-Rounding of `tLC`):** For every `t ≥ 1`, the `t`-dimensional lattice closure
`tLC` has the repaired `t`-rounding property (with `Π_{ij} ≡ π^i_{k_j} (mod 2)` and `1 ≤ |J| ≤ t`). -/
theorem theorem3_tLatticeClosure_hasTRounding {n t : ℕ} (ht : 1 ≤ t) :
    HasTRounding (n := n) t (tLatticeClosure t) := by
  intro P _ hPconv x hxH hcard hround
  simp only [tLatticeClosure, Set.mem_iInter]
  intro π
  let A : Matrix (Fin t) (Fin n) (ZMod 2) := fun i k => (π i k : ZMod 2)
  let b : Fin t → ZMod 2 := fun i => ∑ k ∈ fracSupport x, A i k
  by_cases hb : b = 0
  · -- When `b = 0`, every `π i · x` is already integral; pick any `e ∈ E(x)` and use convexity.
    have hne : (fracSupport x).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨e, he⟩
    have hsing : ({e} : Finset (Fin n)) ⊆ fracSupport x := Finset.singleton_subset_iff.mpr he
    obtain ⟨h0, h1⟩ := hround {e} hsing (by simp) (by simpa using ht)
    have hxP : x ∈ P := mem_of_roundDown_roundUp_convex hPconv hsing h0 h1
    refine subset_convexHull ℚ _ ⟨hxP, fun i => ?_⟩
    rw [isIntVal_intDot_halfIntegral_iff hxH (π i)]
    exact congrFun hb i
  · -- When `b ≠ 0`, Lemma 1 produces `J ⊆ E(x)` with `1 ≤ |J| ≤ t` matching `b`.
    obtain ⟨J, hJsub, hJcard, hJsum⟩ := lemma1_f2_minimal_support A (fracSupport x) b (fun _ => rfl)
    have hJpos : 1 ≤ J.card := by
      by_contra h0
      have hJemp : J = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hb
      funext i
      have hi := hJsum i
      simp [hJemp] at hi
      exact hi.symm
    obtain ⟨h0, h1⟩ := hround J hJsub hJpos hJcard
    have hInt0 : ∀ i : Fin t, IsIntVal (intDot (π i) (roundDown x J)) :=
      fun i => (isIntVal_intDot_roundDown_roundUp hxH hJsub (π i) (hJsum i)).1
    have hInt1 : ∀ i : Fin t, IsIntVal (intDot (π i) (roundUp x J)) :=
      fun i => (isIntVal_intDot_roundDown_roundUp hxH hJsub (π i) (hJsum i)).2
    rw [← midpoint_roundDown_roundUp hJsub]
    exact mem_convexHull_midpoint ⟨h0, hInt0⟩ ⟨h1, hInt1⟩

/-- **Theorem 3 Corollary (`t`-Rounding of `tSC`):** Because `tLC(P) ⊆ tSC(P)`, the `t`-branch
split closure `tSC` also has the `t`-rounding property for every `t ≥ 1`. -/
theorem theorem3_tSplitClosure_hasTRounding {n t : ℕ} (ht : 1 ≤ t) :
    HasTRounding (n := n) t (tSplitClosure t) := by
  intro P hPsub hPconv x hxH hcard hround
  exact tLatticeClosure_subset_tSplitClosure t P
    (theorem3_tLatticeClosure_hasTRounding ht P hPsub hPconv x hxH hcard hround)

/-! ## Section 5: Lemma 2 & Theorem 5 — Complementary Pairs & `1`-Rounding of `1KC` -/

/-- **Lemma 2 (Boolean Hypercube Form):** Any subset `Y` of `{0, 1}^α` (`|α| ≥ 1`) with cardinality
at least `2^{|α| - 1} + 1` contains a complementary pair `y₁, y₂` (`y₂ = !y₁`). -/
theorem lemma2_complementary_pair_bool {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 ≤ Fintype.card α) (Y : Finset (α → Bool))
    (hY : 2 ^ (Fintype.card α - 1) + 1 ≤ Y.card) :
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∀ a : α, y₂ a = !y₁ a := by
  classical
  let flip : (α → Bool) → (α → Bool) := fun y a => !y a
  have hflip_inj : Function.Injective flip := by
    intro u v h
    funext a
    have ha : (!u a) = (!v a) := congrFun h a
    cases hu : u a <;> cases hv : v a <;> simp_all
  have hcard_img : (Y.image flip).card = Y.card := Finset.card_image_of_injective Y hflip_inj
  have hnotdisj : ¬ Disjoint Y (Y.image flip) := by
    intro hdisj
    have hunion : (Y ∪ Y.image flip).card = Y.card + Y.card := by
      rw [Finset.card_union_of_disjoint hdisj, hcard_img]
    have hle : (Y ∪ Y.image flip).card ≤ Fintype.card (α → Bool) := Finset.card_le_univ _
    rw [Fintype.card_fun, Fintype.card_bool] at hle
    have hpow : 2 * 2 ^ (Fintype.card α - 1) = 2 ^ Fintype.card α := by
      have hsplit : Fintype.card α = (Fintype.card α - 1) + 1 := by omega
      conv_rhs => rw [hsplit, pow_succ, mul_comm]
    omega
  rw [Finset.not_disjoint_iff] at hnotdisj
  rcases hnotdisj with ⟨y₂, hy₂Y, hy₂img⟩
  rcases Finset.mem_image.mp hy₂img with ⟨y₁, hy₁Y, rfl⟩
  exact ⟨y₁, hy₁Y, flip y₁, hy₂Y, fun _ => rfl⟩

/-- **Lemma 2 (Rational Cube Form):** Any subset `Y ⊆ {0, 1}^n` (`n ≥ 1`) with cardinality at least
`2^{n - 1} + 1` contains `y₁, y₂ ∈ Y` whose midpoint is `(1 / 2) · 1`. -/
theorem lemma2_complementary_pair_rat {n : ℕ} (hn : 1 ≤ n) (Y : Finset (Fin n → ℚ))
    (hYbool : ∀ y ∈ Y, y ∈ boolCube n) (hYcard : 2 ^ (n - 1) + 1 ≤ Y.card) :
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, (1 / 2 : ℚ) • y₁ + (1 / 2 : ℚ) • y₂ = allHalf n := by
  classical
  let toBool : (Fin n → ℚ) → (Fin n → Bool) := fun y i => decide (y i = 1)
  have htoBool_inj : Set.InjOn toBool (Y : Set (Fin n → ℚ)) := by
    intro u hu v hv huv
    funext i
    have hi : decide (u i = 1) = decide (v i = 1) := congrFun huv i
    rcases hYbool u hu i with hu0 | hu1 <;> rcases hYbool v hv i with hv0 | hv1
    · rw [hu0, hv0]
    · simp [hu0, hv1] at hi
    · simp [hu1, hv0] at hi
    · rw [hu1, hv1]
  let Yb : Finset (Fin n → Bool) := Y.image toBool
  have hYbcard : Yb.card = Y.card := Finset.card_image_of_injOn htoBool_inj
  have hYbge : 2 ^ (Fintype.card (Fin n) - 1) + 1 ≤ Yb.card := by
    rw [Fintype.card_fin, hYbcard]
    exact hYcard
  obtain ⟨b₁, hb₁, b₂, hb₂, hcomp⟩ := lemma2_complementary_pair_bool (by simpa using hn) Yb hYbge
  rcases Finset.mem_image.mp hb₁ with ⟨y₁, hy₁, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨y₂, hy₂, rfl⟩
  refine ⟨y₁, hy₁, y₂, hy₂, ?_⟩
  funext i
  have hci : decide (y₂ i = 1) = !decide (y₁ i = 1) := hcomp i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, allHalf]
  rcases hYbool y₁ hy₁ i with h1 | h1 <;> rcases hYbool y₂ hy₂ i with h2 | h2
  · simp [h1, h2] at hci
  · rw [h1, h2]; norm_num
  · rw [h1, h2]; norm_num
  · simp [h1, h2] at hci

/-- Embed a Boolean assignment on `fracSupport x` into the corresponding `0/1` vertex of the
hypercube face `F(x) = {y ∈ [0, 1]^n | ∀ k ∉ E(x), y k = x k}`. -/
def faceVertex {n : ℕ} (x : Fin n → ℚ) (b : {k : Fin n // k ∈ fracSupport x} → Bool) :
    Fin n → ℚ :=
  fun k => if hk : k ∈ fracSupport x then (if b ⟨k, hk⟩ then 1 else 0) else x k

/-- Every `faceVertex x b` of a half-integral vector `x` lies in `{0, 1}^n`. -/
theorem faceVertex_mem_boolCube {n : ℕ} {x : Fin n → ℚ} (hx : IsHalfIntegral x)
    (b : {k : Fin n // k ∈ fracSupport x} → Bool) :
    faceVertex x b ∈ boolCube n := by
  intro k
  unfold faceVertex
  split_ifs with hk hb
  · exact Or.inr rfl
  · exact Or.inl rfl
  · rcases hx k with h0 | hhalf | h1
    · exact Or.inl h0
    · exact False.elim (hk (mem_fracSupport.mpr hhalf))
    · exact Or.inr h1

/-- Complementary Boolean assignments on `fracSupport x` average to `x`. -/
theorem midpoint_faceVertex_compl {n : ℕ} {x : Fin n → ℚ}
    {b₁ b₂ : {k : Fin n // k ∈ fracSupport x} → Bool} (hcomp : ∀ a, b₂ a = !b₁ a) :
    (1 / 2 : ℚ) • faceVertex x b₁ + (1 / 2 : ℚ) • faceVertex x b₂ = x := by
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, faceVertex]
  by_cases hk : k ∈ fracSupport x
  · have hxk : x k = (1 / 2 : ℚ) := mem_fracSupport.mp hk
    have hck : b₂ ⟨k, hk⟩ = !b₁ ⟨k, hk⟩ := hcomp ⟨k, hk⟩
    simp only [hk, ↓reduceDIte, hck, hxk]
    cases b₁ ⟨k, hk⟩ <;> norm_num
  · simp only [hk, ↓reduceDIte]
    ring

/-- **Theorem 5 (`1`-Rounding of `1KC`):** The `1`-dimensional knapsack closure `1KC` has the
`1`-rounding property. Handles `d = |E(x)| = 1` directly via the midpoint
`x = (1/2)(x^{(j, 0)} + x^{(j, 1)})` and `d ≥ 2` via complementary-pair counting on codimension-1
subfaces. -/
theorem theorem5_oneKnapsackClosure_hasTRounding {n : ℕ} :
    HasTRounding (n := n) 1 (oneKnapsackClosure (n := n)) := by
  classical
  intro P _ hPconv x hxH hcard hround
  simp only [oneKnapsackClosure, tKnapsackClosure, Set.mem_iInter]
  intro π π₀ hvalid
  let p : Fin n → ℤ := π 0
  let p₀ : ℤ := π₀ 0
  have hpvalid : IsValidIntIneq P p p₀ := hvalid 0
  -- First note `x ∈ P` by convexity using any single `j₀ ∈ E(x)`.
  have hne : (fracSupport x).Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨j₀, hj₀⟩
  have hsing0 : ({j₀} : Finset (Fin n)) ⊆ fracSupport x := Finset.singleton_subset_iff.mpr hj₀
  obtain ⟨hx0, hx1⟩ := hround {j₀} hsing0 (by simp) (by simp)
  have hxP : x ∈ P := mem_of_roundDown_roundUp_convex hPconv hsing0 hx0 hx1
  -- Target convex hull set for `(π, π₀)`.
  have htarget_eq :
      {y ∈ boolCube n | ∀ j : Fin 1, intDot (π j) y ≤ (π₀ j : ℚ)} =
      {y ∈ boolCube n | intDot p y ≤ (p₀ : ℚ)} := by
    ext y
    constructor
    · rintro ⟨hb, h⟩; exact ⟨hb, h 0⟩
    · rintro ⟨hb, h⟩; refine ⟨hb, fun j => ?_⟩; fin_cases j; exact h
  rw [htarget_eq]
  let d : ℕ := (fracSupport x).card
  -- Base case `d = 1`: direct midpoint `x = (1/2)(x^{(j₀, 0)} + x^{(j₀, 1)})` (avoids `2^{d-2}`).
  by_cases hd1 : d = 1
  · have hEq : fracSupport x = {j₀} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨hj₀, fun k hk => by
        have hsub : ({j₀, k} : Finset (Fin n)) ⊆ fracSupport x := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        by_contra hne'
        have h2 : 2 ≤ (fracSupport x).card := by
          have := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hne')] at this
          exact this
        omega⟩)
    have hdownBool : roundDown x {j₀} ∈ boolCube n := by
      intro k
      rcases roundDown_isHalfIntegral hxH {j₀} k with h | h | h
      · exact Or.inl h
      · exfalso
        have hk : k ∈ fracSupport (roundDown x {j₀}) := mem_fracSupport.mpr h
        rw [fracSupport_roundDown, hEq, Finset.sdiff_self] at hk
        exact Finset.notMem_empty k hk
      · exact Or.inr h
    have hupBool : roundUp x {j₀} ∈ boolCube n := by
      intro k
      rcases roundUp_isHalfIntegral hxH {j₀} k with h | h | h
      · exact Or.inl h
      · exfalso
        have hk : k ∈ fracSupport (roundUp x {j₀}) := mem_fracSupport.mpr h
        rw [fracSupport_roundUp, hEq, Finset.sdiff_self] at hk
        exact Finset.notMem_empty k hk
      · exact Or.inr h
    rw [← midpoint_roundDown_roundUp hsing0]
    exact mem_convexHull_midpoint ⟨hdownBool, hpvalid _ hx0⟩ ⟨hupBool, hpvalid _ hx1⟩
  · -- Inductive/general case `d ≥ 2`.
    have hd2 : 2 ≤ d := by omega
    let α := {k : Fin n // k ∈ fracSupport x}
    have hαcard : Fintype.card α = d := Fintype.card_coe (fracSupport x)
    let U : Finset (α → Bool) := Finset.univ.filter fun b => intDot p (faceVertex x b) ≤ (p₀ : ℚ)
    let Y : Finset (α → Bool) :=
      Finset.univ.filter fun b => ((p₀ + 1 : ℤ) : ℚ) ≤ intDot p (faceVertex x b)
    have hUY_disj : Disjoint U Y := by
      rw [Finset.disjoint_left]
      intro b hbU hbY
      have h1 : intDot p (faceVertex x b) ≤ (p₀ : ℚ) := (Finset.mem_filter.mp hbU).2
      have h2 : ((p₀ + 1 : ℤ) : ℚ) ≤ intDot p (faceVertex x b) := (Finset.mem_filter.mp hbY).2
      push_cast at h2
      linarith
    have hUY_union : U ∪ Y = Finset.univ := by
      ext b
      simp only [U, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hInt : IsIntVal (intDot p (faceVertex x b)) := by
        have hmem : faceVertex x b ∈ unitCube n ∩ integerPoints n := by
          rw [← boolCube_eq_unitCube_inter_integerPoints n]
          exact faceVertex_mem_boolCube hxH b
        exact isIntVal_intDot_of_mem_integerPoints p hmem.2
      exact isIntVal_le_or_ge_succ hInt p₀
    have hUY_sum : U.card + Y.card = 2 ^ d := by
      rw [← Finset.card_union_of_disjoint hUY_disj, hUY_union, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, hαcard]
    have hUge : 2 ^ (d - 1) + 1 ≤ U.card := by
      by_contra hUle
      push Not at hUle
      have hYge : 2 ^ (d - 1) ≤ Y.card := by
        have hpow : 2 * 2 ^ (d - 1) = 2 ^ d := by
          have hs : d = (d - 1) + 1 := by omega
          conv_rhs => rw [hs, pow_succ, mul_comm]
        omega
      -- Helper: for any `j : α` and `v : Bool`, the slice `Y_{j, v}` has size `≤ 2 ^ (d - 2)`.
      have hslice_le : ∀ (j : α) (v : Bool), (Y.filter fun b => b j = v).card ≤ 2 ^ (d - 2) := by
        intro j v
        by_contra hgt
        push Not at hgt
        let β := {a : α // a ≠ j}
        have hβcard : Fintype.card β = d - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hαcard]
        let proj : (α → Bool) → (β → Bool) := fun b a => b a.1
        let Yv := Y.filter fun b => b j = v
        have hproj_inj : Set.InjOn proj (Yv : Set (α → Bool)) := by
          intro b₁ hb₁ b₂ hb₂ heq
          funext a
          by_cases haj : a = j
          · subst haj
            rw [(Finset.mem_filter.mp hb₁).2, (Finset.mem_filter.mp hb₂).2]
          · exact congrFun heq ⟨a, haj⟩
        let Z : Finset (β → Bool) := Yv.image proj
        have hZcard : Z.card = Yv.card := Finset.card_image_of_injOn hproj_inj
        have hZge : 2 ^ (Fintype.card β - 1) + 1 ≤ Z.card := by
          rw [hβcard, hZcard]
          have : d - 1 - 1 = d - 2 := by omega
          rw [this]
          exact hgt
        obtain ⟨c₁, hc₁, c₂, hc₂, hcomp⟩ :=
          lemma2_complementary_pair_bool (by rw [hβcard]; omega) Z hZge
        rcases Finset.mem_image.mp hc₁ with ⟨b₁, hb₁, rfl⟩
        rcases Finset.mem_image.mp hc₂ with ⟨b₂, hb₂, rfl⟩
        have hb₁Y : b₁ ∈ Y := (Finset.mem_filter.mp hb₁).1
        have hb₂Y : b₂ ∈ Y := (Finset.mem_filter.mp hb₂).1
        have hb₁j : b₁ j = v := (Finset.mem_filter.mp hb₁).2
        have hb₂j : b₂ j = v := (Finset.mem_filter.mp hb₂).2
        have hmid : (1 / 2 : ℚ) • faceVertex x b₁ + (1 / 2 : ℚ) • faceVertex x b₂ =
            if v then roundUp x {j.1} else roundDown x {j.1} := by
          funext k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, faceVertex]
          by_cases hkj : k = j.1
          · subst hkj
            have hjk : j.1 ∈ fracSupport x := j.2
            have heta : (⟨j.1, hjk⟩ : α) = j := Subtype.eta j hjk
            simp only [hjk, ↓reduceDIte, heta, hb₁j, hb₂j]
            cases v
            · simp [roundDown]
            · simp [roundUp]; norm_num
          · by_cases hk : k ∈ fracSupport x
            · have hxk : x k = (1 / 2 : ℚ) := mem_fracSupport.mp hk
              have hne_a : (⟨k, hk⟩ : α) ≠ j := fun heq => hkj (congrArg Subtype.val heq)
              have hck : b₂ ⟨k, hk⟩ = !b₁ ⟨k, hk⟩ := hcomp ⟨⟨k, hk⟩, hne_a⟩
              cases v <;> simp only [↓reduceIte, Bool.false_eq_true, roundDown, roundUp,
                Finset.mem_singleton, hkj, hk, ↓reduceDIte, hck, hxk] <;>
                cases b₁ ⟨k, hk⟩ <;> norm_num
            · cases v <;> simp only [↓reduceIte, Bool.false_eq_true, roundDown, roundUp,
                Finset.mem_singleton, hkj, hk, ↓reduceDIte] <;> ring
        have hmemP : (if v then roundUp x {j.1} else roundDown x {j.1}) ∈ P := by
          have hsing : ({j.1} : Finset (Fin n)) ⊆ fracSupport x :=
            Finset.singleton_subset_iff.mpr j.2
          obtain ⟨h0, h1⟩ := hround {j.1} hsing (by simp) (by simp)
          cases v <;> simp [h0, h1]
        have hleP : intDot p (if v then roundUp x {j.1} else roundDown x {j.1}) ≤ (p₀ : ℚ) :=
          hpvalid _ hmemP
        have hge1 : ((p₀ + 1 : ℤ) : ℚ) ≤ intDot p (faceVertex x b₁) :=
          (Finset.mem_filter.mp hb₁Y).2
        have hge2 : ((p₀ + 1 : ℤ) : ℚ) ≤ intDot p (faceVertex x b₂) :=
          (Finset.mem_filter.mp hb₂Y).2
        have hmidDot : intDot p (if v then roundUp x {j.1} else roundDown x {j.1}) =
            (1 / 2 : ℚ) * intDot p (faceVertex x b₁) +
            (1 / 2 : ℚ) * intDot p (faceVertex x b₂) := by
          rw [← hmid, intDot_add, intDot_smul, intDot_smul]
        push_cast at hge1 hge2
        linarith
      -- Therefore `|Y_{j, false}| = |Y_{j, true}| = 2^{d - 2}` and `|Y| = 2^{d - 1}` for all `j`.
      have hpow2 : 2 ^ (d - 2) + 2 ^ (d - 2) = 2 ^ (d - 1) := by
        have hs : d - 1 = (d - 2) + 1 := by omega
        rw [hs, pow_succ]
        ring
      have hslice_eq : ∀ (j : α),
          (Y.filter fun b => b j = true).card = 2 ^ (d - 2) ∧ Y.card = 2 ^ (d - 1) := by
        intro j
        have hpart : (Y.filter fun b => b j = true).card +
            (Y.filter fun b => b j = false).card = Y.card := by
          have hdisj : Disjoint (Y.filter fun b => b j = true)
              (Y.filter fun b => b j = false) := by
            rw [Finset.disjoint_left]
            intro b h1 h2
            have h1' := (Finset.mem_filter.mp h1).2
            have h2' := (Finset.mem_filter.mp h2).2
            rw [h1'] at h2'; cases h2'
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1
          ext b
          simp only [Finset.mem_union, Finset.mem_filter]
          cases hbj : b j <;> simp
        have hle1 := hslice_le j true
        have hle0 := hslice_le j false
        omega
      -- Every coordinate of `Y` averages to `x k`.
      have hYcard_eq : Y.card = 2 ^ (d - 1) := (hslice_eq ⟨j₀, hj₀⟩).2
      have hYpos : (0 : ℚ) < (Y.card : ℚ) := by
        rw [hYcard_eq]
        exact_mod_cast Nat.pow_pos (show 0 < 2 by omega)
      have hcoord_sum : ∀ k : Fin n, ∑ b ∈ Y, faceVertex x b k = (Y.card : ℚ) * x k := by
        intro k
        by_cases hk : k ∈ fracSupport x
        · have hxk : x k = (1 / 2 : ℚ) := mem_fracSupport.mp hk
          have h1eq : (Y.filter fun b => b ⟨k, hk⟩ = true).card = 2 ^ (d - 2) :=
            (hslice_eq ⟨k, hk⟩).1
          have hsum : ∑ b ∈ Y, faceVertex x b k =
              ((Y.filter fun b => b ⟨k, hk⟩ = true).card : ℚ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [faceVertex, hk, ↓reduceDIte]
            cases b ⟨k, hk⟩ <;> simp
          rw [hsum, h1eq, hYcard_eq, hxk]
          have hpowQ : (2 : ℚ) * ((2 ^ (d - 2) : ℕ) : ℚ) = ((2 ^ (d - 1) : ℕ) : ℚ) := by
            exact_mod_cast (show 2 * 2 ^ (d - 2) = 2 ^ (d - 1) by omega)
          linarith
        · have hsum : ∑ b ∈ Y, faceVertex x b k = ∑ _b ∈ Y, x k :=
            Finset.sum_congr rfl fun b _ => by simp [faceVertex, hk]
          rw [hsum, Finset.sum_const, nsmul_eq_mul]
      -- Summing `p · faceVertex x b ≥ p₀ + 1` over `b ∈ Y` contradicts `p · x ≤ p₀`.
      have hsum_dot : ∑ b ∈ Y, intDot p (faceVertex x b) = (Y.card : ℚ) * intDot p x := by
        simp only [intDot, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, hcoord_sum k]
        ring
      have hsum_ge : (Y.card : ℚ) * ((p₀ + 1 : ℤ) : ℚ) ≤ ∑ b ∈ Y, intDot p (faceVertex x b) := by
        calc
          (Y.card : ℚ) * ((p₀ + 1 : ℤ) : ℚ)
              = ∑ _b ∈ Y, ((p₀ + 1 : ℤ) : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ b ∈ Y, intDot p (faceVertex x b) :=
              Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
      rw [hsum_dot] at hsum_ge
      have hxge : ((p₀ + 1 : ℤ) : ℚ) ≤ intDot p x := le_of_mul_le_mul_left hsum_ge hYpos
      have hxle : intDot p x ≤ (p₀ : ℚ) := hpvalid x hxP
      push_cast at hxge
      linarith
    -- Now `|U| ≥ 2^{d - 1} + 1`: apply Lemma 2 on `α → Bool` to obtain a complementary pair in `U`.
    obtain ⟨b₁, hb₁, b₂, hb₂, hcomp⟩ :=
      lemma2_complementary_pair_bool (by rw [hαcard]; omega) U (by rw [hαcard]; exact hUge)
    rw [← midpoint_faceVertex_compl hcomp]
    exact mem_convexHull_midpoint
      ⟨faceVertex_mem_boolCube hxH b₁, (Finset.mem_filter.mp hb₁).2⟩
      ⟨faceVertex_mem_boolCube hxH b₂, (Finset.mem_filter.mp hb₂).2⟩

end PNP.DashD21LatticeSplitClosuresCore
