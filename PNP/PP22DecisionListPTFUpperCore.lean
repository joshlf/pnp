/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PP22RationalIntervalApproxCore

/-! # Decision-List PTF Upper Bounds on the Boolean Cube (`PP22` Theorems 4–5 & Corollary 1)
Second module for Podolskii–Proskurin, *"Polynomial Threshold Functions for Decision Lists"*, *ISAAC* LIPIcs 248:52
(`https://doi.org/10.4230/LIPIcs.ISAAC.2022.52`, `https://doi.org/10.48550/arXiv.2207.09371`): exact integer clearing
of `P_{N, d, ε}`, `PolyExpr` to `MvPolynomial`/`KS04.IsPTF` bridges, variable canonicalization (`[PP22-E4..E5]`),
`[PP22-E3..E4]` refutations, and modified/cube decision-list PTF upper bounds (`Theorems 4–5`, `Corollary 1`). -/
set_option autoImplicit false
namespace PNP.PP22DecisionListPTFUpperCore
open scoped BigOperators
open Polynomial
open Finset (range Icc)
open PNP.AlonVuAndPodolskiiPTFWeightLB (PolyExpr IsBitVec)
open PNP.PP22RationalIntervalApproxCore
noncomputable section
local notation "i2q" => Int.castRingHom ℚ

/-! ## Section 1: Exact Integer Denominator Clearing of `P_{N, d, ε}` & `PolyExpr` Substitution -/
/-- Cleared integer numerator `(50 N^{⌈√N⌉}) · q*(t) ∈ ℤ[X]` for `N ≥ 2`. -/
def qStarClearedZ (N : ℕ) : ℤ[X] :=
  homogClear (chebZ (ceilSqrt N)) (ceilSqrt N) (N : ℤ) (C ((N : ℤ) + 2) - X) + C ((N : ℤ) ^ ceilSqrt N)
/-- Positive integer clearing constant `(50 N^{⌈√N⌉})^{20 r}` for `p₃(t)`. -/
def p3ClearConst (N r : ℕ) : ℤ := (50 * (N : ℤ) ^ ceilSqrt N) ^ (20 * r)
/-- Cleared integer polynomial `(50 N^{⌈√N⌉})^{20 r} · p₃(t) ∈ ℤ[X]`. -/
def p3ClearedZ (N r : ℕ) : ℤ[X] := homogClear (bernsteinTailZ r) (20 * r) (50 * (N : ℤ) ^ ceilSqrt N) (qStarClearedZ N)
/-- Cleared integer polynomial `(6 A)^D · p₂(p₁(t)) ∈ ℤ[X]`. -/
def p2CompClearedZ (N d D : ℕ) : ℤ[X] := homogClear (p2Z d D) D (6 * p1DenomA N) (p1ClearedZ N)
/-- Positive integer clearing constant `C_{N, d, ε} > 0` for `pp22IntervalPolyQ N d ε` (`PP22` Theorem 3). -/
def pp22ClearConst (N d : ℕ) (ε : ℚ) : ℤ := if N < 2 then 1
  else (6 * p1DenomA N) ^ (d + pp22TaylorDeg d ε) * p3ClearConst N (pp22BernsteinBlocks d ε)
/-- Cleared integer polynomial `C_{N, d, ε} · P_{N, d, ε}(t) ∈ ℤ[X]` (`PP22` Theorem 3 "Moreover"). -/
def pp22IntervalClearedZ (N d : ℕ) (ε : ℚ) : ℤ[X] := if N < 2 then 1
  else (p1ClearedZ N) ^ d * p2CompClearedZ N d (pp22TaylorDeg d ε) * p3ClearedZ N (pp22BernsteinBlocks d ε)
private theorem qStarClearedZ_map_rat {N : ℕ} (hN : 2 ≤ N) :
    C (1 / (50 * (N : ℚ) ^ ceilSqrt N)) * (qStarClearedZ N).map i2q = qStarPolyQ N := by
  have hNz : (N : ℤ) ≠ 0 := (by omega); have hNq : (N : ℚ) ≠ 0 := (by positivity)
  have hNm : (N : ℚ) ^ ceilSqrt N ≠ 0 := pow_ne_zero _ hNq
  have hlin : C (1 / ((N : ℤ) : ℚ)) * (C ((N : ℤ) + 2) - X).map i2q = C (1 + 2 / (N : ℚ)) - C (1 / (N : ℚ)) * X := by
    rw [Polynomial.map_sub, map_C, map_X, eq_intCast]; push_cast
    rw [mul_sub, ← C_mul]; congr 1; congr 1; field_simp [hNq]
  unfold qStarClearedZ qStarPolyQ
  rw [Polynomial.map_add, homogClear_map_rat (chebZ_natDegree (ceilSqrt N)).le hNz, hlin, map_C, eq_intCast]
  push_cast; rw [mul_add, mul_add, ← mul_assoc, ← C_mul]; congr 1
  · congr 2; field_simp [hNm]
  · rw [mul_one]; congr 1; field_simp [hNm]
private theorem p3ClearedZ_map_rat {N : ℕ} (hN : 2 ≤ N) (r : ℕ) :
    (p3ClearedZ N r).map i2q = C (p3ClearConst N r : ℚ) * p3PolyQ N r := by
  have hM : (50 * (N : ℤ) ^ ceilSqrt N) ≠ 0 := (by positivity); unfold p3ClearedZ p3ClearConst p3PolyQ
  rw [homogClear_map_rat (bernsteinTailZ_natDegree_le r) hM]; push_cast; rw [qStarClearedZ_map_rat hN]; rfl
private theorem p2CompClearedZ_map_rat {N : ℕ} (hN : 1 ≤ N) (d D : ℕ) :
    (p2CompClearedZ N d D).map i2q = C ((6 * (p1DenomA N : ℚ)) ^ D) * (p2Q d D).comp (p1PolyQ N) := by
  have h6A : 6 * p1DenomA N ≠ 0 := (by have := p1DenomA_pos hN; omega)
  unfold p2CompClearedZ p2Q p1PolyQ; rw [homogClear_map_rat (p2Z_natDegree_le d D) h6A]; push_cast; rfl
/-- `pp22ClearConst N d ε` is strictly positive for all `N, d, ε`. -/
theorem pp22ClearConst_pos (N d : ℕ) (ε : ℚ) : 0 < pp22ClearConst N d ε := by
  unfold pp22ClearConst p3ClearConst; split_ifs with hN2
  · norm_num
  · have hA := p1DenomA_pos (by omega : 1 ≤ N); have hN : (0 : ℤ) < (N : ℤ) := (by omega); positivity
/-- **`PP22` Theorem 3 Integer Clearing Identity (`pp22ClearConst_mul_intervalPolyQ`):** `C_{N, d, ε} · P_{N, d,
  ε}(t)` equals `(pp22IntervalClearedZ N d ε).map ℚ` identically. -/
theorem pp22ClearConst_mul_intervalPolyQ (N d : ℕ) (ε : ℚ) :
    C (pp22ClearConst N d ε : ℚ) * pp22IntervalPolyQ N d ε = (pp22IntervalClearedZ N d ε).map i2q := by
  unfold pp22ClearConst pp22IntervalPolyQ pp22IntervalClearedZ; split_ifs with hN2
  · simp
  · have hN : 2 ≤ N := (by omega)
    have hN1 : 1 ≤ N := (by omega)
    have hp1d : ((p1ClearedZ N) ^ d).map i2q = C ((6 * (p1DenomA N : ℚ)) ^ d) * (p1PolyQ N) ^ d := by
      rw [Polynomial.map_pow, ← six_mul_A_mul_p1PolyQ hN1, mul_pow, C_pow]
    rw [Polynomial.map_mul, Polynomial.map_mul, hp1d, p2CompClearedZ_map_rat hN1, p3ClearedZ_map_rat hN]
    push_cast; rw [pow_add, C_mul, C_mul]; ring
/-- Explicit `N^{O((d + log(1/ε)) √N)}` upper bound on `pp22ClearConst N d ε`. -/
theorem pp22ClearConst_le (N d : ℕ) (ε : ℚ) : (pp22ClearConst N d ε).natAbs ≤
      (54 * max 2 N) ^ ((d + pp22TaylorDeg d ε) * p1ChebDeg N + 20 * pp22BernsteinBlocks d ε * ceilSqrt N) := by
  have hbase_pos : 1 ≤ 54 * max 2 N := (by omega); unfold pp22ClearConst p3ClearConst; split_ifs with hN2
  · exact Nat.one_le_pow _ _ hbase_pos
  · have hN : 2 ≤ N := (by omega)
    rw [Nat.max_eq_right hN]; set s := p1ChebDeg N; set m := ceilSqrt N
    have hs1 : 1 ≤ s := Nat.succ_pos _; have hm2 : 2 ≤ m := two_le_ceilSqrt hN
    have hA_pos : 0 < p1DenomA N := p1DenomA_pos (by omega)
    have h6A_le : (6 * p1DenomA N).natAbs ≤ (54 * N) ^ s := by
      have h1 : 6 * p1DenomA N ≤ 6 * (9 * (N : ℤ)) ^ s :=
        Int.mul_le_mul_of_nonneg_left (p1DenomA_le_nine_mul_pow (by omega)) (by norm_num)
      have h2 : (6 * p1DenomA N).natAbs ≤ 6 * (9 * N) ^ s := by
        have hcast : ((6 * p1DenomA N).natAbs : ℤ) ≤ ((6 * (9 * N) ^ s : ℕ) : ℤ) := by
          rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]; simpa using h1
        exact_mod_cast hcast
      have h6s : 6 ≤ 6 ^ s := (by simpa using Nat.pow_le_pow_right (by omega : 0 < 6) hs1)
      exact h2.trans ((Nat.mul_le_mul_right _ h6s).trans_eq (by rw [← mul_pow]; congr 1; ring))
    have h50_le : (50 * (N : ℤ) ^ m).natAbs ≤ (54 * N) ^ m := by
      rw [show (50 * (N : ℤ) ^ m) = ((50 * N ^ m : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
      have h50 : 50 ≤ 54 ^ m := (by norm_num : 50 ≤ 54 ^ 2).trans (Nat.pow_le_pow_right (by omega) hm2)
      exact (Nat.mul_le_mul_right _ h50).trans_eq (by rw [← mul_pow])
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]; (conv_rhs => rw [pow_add]); refine Nat.mul_le_mul ?_ ?_
    · exact (Nat.pow_le_pow_left h6A_le _).trans_eq (by rw [← pow_mul]; congr 1; ring)
    · exact (Nat.pow_le_pow_left h50_le _).trans_eq (by rw [← pow_mul]; congr 1; ring)
/-- Exact weight relation `polyWeightZ (pp22IntervalClearedZ N d ε) = C_{N, d, ε} · polyWeightQ P_{N, d, ε}`. -/
theorem polyWeightZ_pp22IntervalClearedZ_eq (N d : ℕ) (ε : ℚ) : (polyWeightZ (pp22IntervalClearedZ N d ε) : ℚ) =
      (pp22ClearConst N d ε : ℚ) * polyWeightQ (pp22IntervalPolyQ N d ε) := by
  have hpos : (0 : ℚ) < (pp22ClearConst N d ε : ℚ) := (by exact_mod_cast pp22ClearConst_pos N d ε)
  rw [← polyWeightQ_map_int, ← pp22ClearConst_mul_intervalPolyQ, polyWeightQ_C_mul, abs_of_pos hpos]
/-- Degree bound for `pp22IntervalClearedZ N d ε` matching `pp22IntervalPolyQ N d ε`. -/
theorem pp22IntervalClearedZ_natDegree_le (N d : ℕ) {ε : ℚ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    (pp22IntervalClearedZ N d ε).natDegree ≤
      (d + pp22TaylorDeg d ε) * Nat.sqrt (2 * N) + 20 * pp22BernsteinBlocks d ε * ceilSqrt N := by
  have hc : (pp22ClearConst N d ε : ℚ) ≠ 0 := (by exact_mod_cast (pp22ClearConst_pos N d ε).ne')
  have hinj : Function.Injective i2q := fun _ _ h => Int.cast_injective h
  rw [← natDegree_map_eq_of_injective hinj (pp22IntervalClearedZ N d ε),
    ← pp22ClearConst_mul_intervalPolyQ, natDegree_C_mul hc]
  exact (pp22_thm_3_rational_interval_approx N d hε0 hε_half).2.2.2.1
private theorem eval_map_i2q_int (U : ℤ[X]) (z : ℤ) : (U.map i2q).eval (z : ℚ) = ((U.eval z : ℤ) : ℚ) := by
  induction U using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, hp, hq]
  | monomial k a => simp
/-- Boolean `{0, 1}` vector encoded in `ℤ`: `true ↦ 1`, `false ↦ 0`. -/
def boolToBitZ {n : ℕ} (x : Fin n → Bool) : Fin n → ℤ := fun i => if x i then 1 else 0
/-- Decode an integer vector `Fin n → ℤ` to `Fin n → Bool` via `x i = 1`. -/
def bitVecToBool {n : ℕ} (x : Fin n → ℤ) : Fin n → Bool := fun i => decide (x i = 1)
/-- `boolToBitZ x` always satisfies `IsBitVec`. -/
theorem isBitVec_boolToBitZ {n : ℕ} (x : Fin n → Bool) : IsBitVec (boolToBitZ x) := fun i => by
  unfold boolToBitZ; cases x i <;> simp
/-- `bitVecToBool (boolToBitZ x) = x` on all `x : Fin n → Bool`. -/
@[simp] theorem bitVecToBool_boolToBitZ {n : ℕ} (x : Fin n → Bool) :
    bitVecToBool (boolToBitZ x) = x := by
  funext i; unfold bitVecToBool boolToBitZ; cases x i <;> simp
/-- On `IsBitVec x`, `boolToBitZ (bitVecToBool x) = x`. -/
theorem boolToBitZ_bitVecToBool {n : ℕ} {x : Fin n → ℤ} (hx : IsBitVec x) : boolToBitZ (bitVecToBool x) = x := by
  funext i; unfold boolToBitZ bitVecToBool; rcases hx i with h | h <;> simp [h]
/-- Rational formal sum of monomials `∑ (coeff, vars)` over `n` variables for `ℚ`-approximants. -/
abbrev QPolyExpr (n : ℕ) := List (ℚ × List (Fin n))
/-- Evaluate a `QPolyExpr n` at `x : Fin n → ℤ`. -/
def QPolyExpr.eval {n : ℕ} (p : QPolyExpr n) (x : Fin n → ℤ) : ℚ := (p.map fun t => t.1 * ((t.2.map x).prod : ℚ)).sum
/-- Total `L₁` coefficient weight `∑ |c|` of a `QPolyExpr n`. -/
def QPolyExpr.weight {n : ℕ} (p : QPolyExpr n) : ℚ := (p.map fun t => |t.1|).sum
/-- Degree bound predicate on `QPolyExpr n`. -/
def QPolyExpr.HasDegBound {n : ℕ} (p : QPolyExpr n) (d : ℕ) : Prop := ∀ t ∈ p, t.2.length ≤ d
/-- Scalar multiple `c · p` of a `QPolyExpr n`. -/
def QPolyExpr.smul {n : ℕ} (c : ℚ) (p : QPolyExpr n) : QPolyExpr n := p.map fun t => (c * t.1, t.2)
/-- Cast an integer `PolyExpr n` into `QPolyExpr n`. -/
def polyExprToQ {n : ℕ} (p : PolyExpr n) : QPolyExpr n := p.map fun t => ((t.1 : ℚ), t.2)
private theorem qPolyExpr_smul_eval {n : ℕ} (c : ℚ) (p : QPolyExpr n) (x : Fin n → ℤ) :
    QPolyExpr.eval (QPolyExpr.smul c p) x = c * QPolyExpr.eval p x := by
  induction p with | nil => simp [QPolyExpr.smul, QPolyExpr.eval] | cons t p ih =>
    simp only [QPolyExpr.smul, QPolyExpr.eval, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
private theorem qPolyExpr_smul_weight {n : ℕ} (c : ℚ) (p : QPolyExpr n) :
    QPolyExpr.weight (QPolyExpr.smul c p) = |c| * QPolyExpr.weight p := by
  induction p with | nil => simp [QPolyExpr.smul, QPolyExpr.weight] | cons t p ih =>
    simp only [QPolyExpr.smul, QPolyExpr.weight, List.map_cons, List.sum_cons, abs_mul] at ih ⊢; rw [ih]; ring
private theorem qPolyExpr_smul_deg {n d : ℕ} (c : ℚ) {p : QPolyExpr n} (hp : QPolyExpr.HasDegBound p d) :
    QPolyExpr.HasDegBound (QPolyExpr.smul c p) d := fun t ht => by
  simp only [QPolyExpr.smul, List.mem_map] at ht; obtain ⟨u, hu, rfl⟩ := ht; exact hp u hu
private theorem abs_intCast_eq_natAbs (z : ℤ) : |(z : ℚ)| = (z.natAbs : ℚ) := by
  have hnn : (0 : ℚ) ≤ (z.natAbs : ℚ) := Nat.cast_nonneg _
  rcases Int.natAbs_eq z with h | h
  · rw [(congrArg (Int.cast : ℤ → ℚ) h).trans (Int.cast_natCast _), abs_of_nonneg hnn]
  · rw [(congrArg (Int.cast : ℤ → ℚ) h).trans (by rw [Int.cast_neg, Int.cast_natCast]), abs_neg, abs_of_nonneg hnn]
private theorem polyExprToQ_eval {n : ℕ} (p : PolyExpr n) (x : Fin n → ℤ) :
    QPolyExpr.eval (polyExprToQ p) x = (PolyExpr.eval p x : ℚ) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [polyExprToQ, QPolyExpr.eval, List.map_cons, List.sum_cons, PolyExpr.eval_cons] at ih ⊢
    rw [Int.cast_add, Int.cast_mul, ih]
private theorem polyExprToQ_weight {n : ℕ} (p : PolyExpr n) :
    QPolyExpr.weight (polyExprToQ p) = (PolyExpr.weight p : ℚ) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [polyExprToQ, QPolyExpr.weight, List.map_cons, List.sum_cons, PolyExpr.weight_cons] at ih ⊢
    rw [Nat.cast_add, abs_intCast_eq_natAbs, ih]
private theorem polyExprToQ_deg {n d : ℕ} {p : PolyExpr n} (hp : PolyExpr.HasDegBound p d) :
    QPolyExpr.HasDegBound (polyExprToQ p) d := fun t ht => by
  simp only [polyExprToQ, List.mem_map] at ht; obtain ⟨u, hu, rfl⟩ := ht; exact hp u hu
/-- `PolyExpr.eval` distributes over list concatenation `++`. -/
theorem polyExpr_eval_append {n : ℕ} (p q : PolyExpr n) (x : Fin n → ℤ) :
    PolyExpr.eval (p ++ q) x = PolyExpr.eval p x + PolyExpr.eval q x := by
  induction p with | nil => simp | cons t p ih => simp only [List.cons_append, PolyExpr.eval_cons, ih]; ring
/-- `PolyExpr.weight` is additive over list concatenation `++`. -/
theorem polyExpr_weight_append {n : ℕ} (p q : PolyExpr n) :
    PolyExpr.weight (p ++ q) = PolyExpr.weight p + PolyExpr.weight q := by
  induction p with | nil => simp | cons t p ih => simp only [List.cons_append, PolyExpr.weight_cons, ih]; omega
/-- `PolyExpr.HasDegBound` is preserved under list concatenation `++`. -/
theorem polyExpr_deg_append {n d : ℕ} {p q : PolyExpr n}
    (hp : PolyExpr.HasDegBound p d) (hq : PolyExpr.HasDegBound q d) :
    PolyExpr.HasDegBound (p ++ q) d := fun t ht => (List.mem_append.mp ht).elim (hp t) (hq t)
/-- Monotonicity of `PolyExpr.HasDegBound` in the degree bound. -/
theorem polyExpr_deg_mono {n d₁ d₂ : ℕ} {p : PolyExpr n}
    (hp : PolyExpr.HasDegBound p d₁) (hd : d₁ ≤ d₂) : PolyExpr.HasDegBound p d₂ := fun t ht => (hp t ht).trans hd
/-- `PolyExpr.smul` multiplies evaluation by `k`. -/
theorem polyExpr_smul_eval {n : ℕ} (k : ℤ) (p : PolyExpr n) (x : Fin n → ℤ) :
    PolyExpr.eval (PolyExpr.smul k p) x = k * PolyExpr.eval p x := by
  induction p with | nil => simp [PolyExpr.smul] | cons t p ih =>
    simp only [PolyExpr.smul, List.map_cons, PolyExpr.eval_cons] at ih ⊢; rw [ih]; ring
/-- `PolyExpr.smul` multiplies `L₁` weight by `k.natAbs`. -/
theorem polyExpr_smul_weight {n : ℕ} (k : ℤ) (p : PolyExpr n) :
    PolyExpr.weight (PolyExpr.smul k p) = k.natAbs * PolyExpr.weight p := by
  induction p with | nil => simp [PolyExpr.smul] | cons t p ih =>
    simp only [PolyExpr.smul, List.map_cons, PolyExpr.weight_cons] at ih ⊢; rw [ih, Int.natAbs_mul]; ring
/-- `PolyExpr.smul` preserves `HasDegBound`. -/
theorem polyExpr_smul_deg {n d : ℕ} (k : ℤ) {p : PolyExpr n} (hp : PolyExpr.HasDegBound p d) :
    PolyExpr.HasDegBound (PolyExpr.smul k p) d := fun t ht => by
  simp only [PolyExpr.smul, List.mem_map] at ht; obtain ⟨u, hu, rfl⟩ := ht; exact hp u hu
private theorem polyExpr_mul_weight_le {n : ℕ} (a b : PolyExpr n) :
    PolyExpr.weight (PolyExpr.mul a b) ≤ PolyExpr.weight a * PolyExpr.weight b := by
  induction a with
  | nil => simp [PolyExpr.mul]
  | cons t a ih =>
    have hcons : PolyExpr.mul (t :: a) b = (b.map fun t2 => (t.1 * t2.1, t.2 ++ t2.2)) ++ PolyExpr.mul a b := rfl
    have hmap : PolyExpr.weight (b.map fun t2 => (t.1 * t2.1, t.2 ++ t2.2)) = t.1.natAbs * PolyExpr.weight b := by
      clear ih hcons a; induction b with | nil => simp | cons t2 b ihb =>
        simp only [List.map_cons, PolyExpr.weight_cons, Int.natAbs_mul] at ihb ⊢; rw [ihb]; ring
    rw [hcons, polyExpr_weight_append, PolyExpr.weight_cons, hmap, Nat.add_mul]; exact Nat.add_le_add_left ih _
/-- Formal power `A^k` of a `PolyExpr n`. -/
def polyExprPow {n : ℕ} (A : PolyExpr n) : ℕ → PolyExpr n
  | 0 => [(1, [])]
  | k + 1 => PolyExpr.mul (polyExprPow A k) A
private theorem polyExprPow_spec {n dA : ℕ} (A : PolyExpr n) (hA : PolyExpr.HasDegBound A dA) (k : ℕ) :
    (∀ x, PolyExpr.eval (polyExprPow A k) x = (PolyExpr.eval A x) ^ k) ∧
    PolyExpr.HasDegBound (polyExprPow A k) (k * dA) ∧ PolyExpr.weight (polyExprPow A k) ≤ (PolyExpr.weight A) ^ k := by
  induction k with
  | zero =>
    refine ⟨fun _ => by simp [polyExprPow], fun t ht => ?_, by simp [polyExprPow]⟩
    simp only [polyExprPow, List.mem_singleton] at ht; subst ht; simp
  | succ k ih =>
    refine ⟨fun x => by rw [polyExprPow, PolyExpr.mul_eval, ih.1 x, pow_succ],
      by rw [Nat.succ_mul]; exact PolyExpr.mul_deg ih.2.1 hA,
      (polyExpr_mul_weight_le _ _).trans ((Nat.mul_le_mul_right _ ih.2.2).trans_eq (pow_succ _ _).symm)⟩
/-- Univariate-into-multivariate polynomial substitution `U(A(x))` for `U : ℤ[X]` of degree `≤ D`. -/
def evalUnivarPolyExpr {n : ℕ} (U : ℤ[X]) (D : ℕ) (A : PolyExpr n) : PolyExpr n :=
  (List.range (D + 1)).flatMap fun k => PolyExpr.smul (U.coeff k) (polyExprPow A k)
/-- Exact evaluation, degree, and `[PP22-E3]` submultiplicative weight bound for `evalUnivarPolyExpr`. -/
theorem evalUnivarPolyExpr_spec {n D dA : ℕ} {U : ℤ[X]} (hU : U.natDegree ≤ D)
    {A : PolyExpr n} (hA : PolyExpr.HasDegBound A dA) :
    (∀ x, PolyExpr.eval (evalUnivarPolyExpr U D A) x = U.eval (PolyExpr.eval A x)) ∧
    PolyExpr.HasDegBound (evalUnivarPolyExpr U D A) (D * dA) ∧
    PolyExpr.weight (evalUnivarPolyExpr U D A) ≤ polyWeightZ U * (max 1 (PolyExpr.weight A)) ^ D := by
  let term (k : ℕ) : PolyExpr n := PolyExpr.smul (U.coeff k) (polyExprPow A k)
  have hflat : ∀ m : ℕ,
      (∀ x, PolyExpr.eval ((List.range m).flatMap term) x = ∑ k ∈ range m, U.coeff k * (PolyExpr.eval A x) ^ k) ∧
      (∀ _ : m ≤ D + 1, PolyExpr.HasDegBound ((List.range m).flatMap term) (D * dA)) ∧
      (∀ _ : m ≤ D + 1, PolyExpr.weight ((List.range m).flatMap term) ≤
        (∑ k ∈ range m, (U.coeff k).natAbs) * (max 1 (PolyExpr.weight A)) ^ D) := fun m => by
    induction m with
    | zero => exact ⟨fun _ => by simp, fun _ _ h => False.elim (List.not_mem_nil h), fun _ => by simp⟩
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      obtain ⟨hev, hdeg, hwt⟩ := polyExprPow_spec A hA m
      refine ⟨fun x => by
        rw [polyExpr_eval_append, ih.1 x, Finset.sum_range_succ]; dsimp [term]
        rw [polyExpr_smul_eval, hev x], fun hm => ?_, fun hm => ?_⟩
      · exact polyExpr_deg_append (ih.2.1 (by omega))
          (polyExpr_smul_deg _ (polyExpr_deg_mono hdeg (Nat.mul_le_mul_right dA (by omega))))
      · rw [polyExpr_weight_append, Finset.sum_range_succ, Nat.add_mul]
        refine Nat.add_le_add (ih.2.2 (by omega)) ?_
        dsimp [term]; rw [polyExpr_smul_weight]; refine Nat.mul_le_mul_left _ (hwt.trans ?_)
        exact (Nat.pow_le_pow_left (Nat.le_max_right 1 _) m).trans
          (Nat.pow_le_pow_right (Nat.le_max_left 1 _) (by omega))
  obtain ⟨h1, h2, h3⟩ := hflat (D + 1); refine ⟨fun x => ?_, h2 (le_refl _), (h3 (le_refl _)).trans ?_⟩
  · rw [evalUnivarPolyExpr, h1 x, eval_eq_sum_range' (Nat.lt_succ_of_le hU)]
  · have hsup : U.support ⊆ range (D + 1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans hU))
    have heq : ∑ k ∈ range (D + 1), (U.coeff k).natAbs = polyWeightZ U :=
      (Finset.sum_subset hsup fun _ _ hi => by rw [notMem_support_iff.mp hi]; rfl).symm
    rw [heq]
/-- For any `PolyExpr n`, `|p.eval x| ≤ p.weight` at every `{0, 1}` input `IsBitVec x`. -/
theorem abs_polyExpr_eval_le_weight {n : ℕ} (p : PolyExpr n) {x : Fin n → ℤ} (hx : IsBitVec x) :
    (PolyExpr.eval p x).natAbs ≤ PolyExpr.weight p := by
  have hprod : ∀ vs : List (Fin n), ((vs.map x).prod).natAbs ≤ 1 := fun vs => by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, Int.natAbs_mul]
      have hv : (x v).natAbs ≤ 1 := by rcases hx v with h | h <;> simp [h]
      exact (Nat.mul_le_mul hv ih).trans (by omega)
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [PolyExpr.eval_cons, PolyExpr.weight_cons]; refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    rw [Int.natAbs_mul]; exact (Nat.mul_le_mul_left _ (hprod t.2)).trans (by omega)
/-- Convert a `PolyExpr n` into `MvPolynomial (Fin n) ℝ` preserving degree and real evaluation. -/
def polyExprToMvPolyR {n : ℕ} (p : PolyExpr n) : MvPolynomial (Fin n) ℝ :=
  (p.map fun t => MvPolynomial.C (t.1 : ℝ) * (t.2.map MvPolynomial.X).prod).sum
/-- `polyExprToMvPolyR` evaluates to `(PolyExpr.eval p x : ℝ)` and satisfies `totalDegree ≤ d`. -/
theorem polyExprToMvPolyR_spec {n d : ℕ} {p : PolyExpr n} (hp : PolyExpr.HasDegBound p d) :
    (polyExprToMvPolyR p).totalDegree ≤ d ∧
    ∀ x : Fin n → ℤ, MvPolynomial.eval (fun i => (x i : ℝ)) (polyExprToMvPolyR p) = (PolyExpr.eval p x : ℝ) := by
  have hprod : ∀ vs : List (Fin n),
      ((vs.map MvPolynomial.X : List (MvPolynomial (Fin n) ℝ)).prod).totalDegree ≤ vs.length ∧ ∀ x : Fin n → ℤ,
        MvPolynomial.eval (fun i => (x i : ℝ)) ((vs.map MvPolynomial.X).prod) = ((vs.map x).prod : ℝ) := fun vs => by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_, fun x => ?_⟩
      · rw [MvPolynomial.totalDegree_X, Nat.add_comm 1]; exact Nat.add_le_add_right ih.1 1
      · rw [map_mul, MvPolynomial.eval_X, ih.2 x]; push_cast; rfl
  induction p with
  | nil => exact ⟨by simp [polyExprToMvPolyR], fun _ => by simp [polyExprToMvPolyR]⟩
  | cons t qs ih =>
    obtain ⟨ih_deg, ih_ev⟩ := ih fun u hu => hp u (List.mem_cons_of_mem t hu)
    simp only [polyExprToMvPolyR, List.map_cons, List.sum_cons] at ih_deg ih_ev ⊢
    refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih_deg), fun x => ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]; exact (hprod t.2).1.trans (hp t List.mem_cons_self)
    · rw [map_add, map_mul, MvPolynomial.eval_C, (hprod t.2).2 x, ih_ev x, PolyExpr.eval_cons]; push_cast; rfl
/-- Bridge from `AlonVuAndPodolskiiPTFWeightLB.IsPTF` on `IsBitVec` to `KS04ChebyshevAndDecisionListPTFCore.IsPTF` on
  `Fin n → Bool`. -/
theorem polyExpr_isPTF_to_ks04 {n d : ℕ} (f : (Fin n → Bool) → Bool) (p : PolyExpr n)
    (hp : PNP.AlonVuAndPodolskiiPTFWeightLB.IsPTF d IsBitVec (fun x => f (bitVecToBool x)) p) :
    PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF f d := by
  let pStrict : PolyExpr n := (1, []) :: PolyExpr.smul 2 p
  have hdeg : PolyExpr.HasDegBound pStrict d := fun t ht => by
    rcases List.mem_cons.mp ht with rfl | hmem
    · simp
    · exact polyExpr_smul_deg 2 hp.1 t hmem
  obtain ⟨hmv_deg, hmv_ev⟩ := polyExprToMvPolyR_spec hdeg
  rw [PNP.KS04ChebyshevAndDecisionListPTFCore.isPTF_iff_mvPolynomial]
  refine ⟨polyExprToMvPolyR pStrict, hmv_deg, fun b => ?_⟩
  have hbit_eq : (fun i => PNP.KS04ChebyshevAndDecisionListPTFCore.bit (b i)) =
      fun i => ((boolToBitZ b i : ℤ) : ℝ) := by
    funext i; unfold boolToBitZ PNP.KS04ChebyshevAndDecisionListPTFCore.bit; cases b i <;> simp
  dsimp only; rw [hbit_eq, hmv_ev (boolToBitZ b)]; have hiff := hp.2 (boolToBitZ b) (isBitVec_boolToBitZ b)
  dsimp only at hiff; rw [bitVecToBool_boolToBitZ] at hiff
  have hev : PolyExpr.eval pStrict (boolToBitZ b) = 1 + 2 * PolyExpr.eval p (boolToBitZ b) := by
    simp [pStrict, polyExpr_smul_eval]
  refine ⟨fun htrue => ?_, fun hfalse => ?_⟩
  · have hge0 : 0 ≤ PolyExpr.eval p (boolToBitZ b) := hiff.mpr htrue
    exact_mod_cast (by omega : (0 : ℤ) < PolyExpr.eval pStrict (boolToBitZ b))
  · have hlt0 : PolyExpr.eval p (boolToBitZ b) < 0 := by
      by_contra hge; exact Bool.false_ne_true (hfalse.symm.trans (hiff.mp (not_lt.mp hge)))
    exact_mod_cast (by omega : PolyExpr.eval pStrict (boolToBitZ b) < (0 : ℤ))

/-! ## Section 2: Literal Decision Lists, Modified Decision Lists, & Variable Canonicalization -/
/-- A Boolean literal `(v, pol)`: `(v, true)` represents `x_v`, `(v, false)` represents `¬x_v`. -/
abbrev Lit (n : ℕ) := Fin n × Bool
/-- Boolean evaluation of a literal `l : Lit n` on `x : Fin n → Bool`. -/
def Lit.evalBool {n : ℕ} (l : Lit n) (x : Fin n → Bool) : Bool := if l.2 then x l.1 else !(x l.1)
/-- Degree-`1` integer `PolyExpr n` representing `l̃(x) ∈ {0, 1}` on `{0, 1}^n`. -/
def Lit.toPolyExpr {n : ℕ} (l : Lit n) : PolyExpr n := if l.2 then [(1, [l.1])] else [(1, []), (-1, [l.1])]
/-- Evaluation, degree-`1`, and weight-`≤ 2` properties of `Lit.toPolyExpr`. -/
theorem lit_toPolyExpr_spec {n : ℕ} (l : Lit n) :
    (∀ b : Fin n → Bool, PolyExpr.eval l.toPolyExpr (boolToBitZ b) = if l.evalBool b then 1 else 0) ∧
    PolyExpr.HasDegBound l.toPolyExpr 1 ∧ PolyExpr.weight l.toPolyExpr ≤ 2 := by
  rcases l with ⟨v, _ | _⟩ <;> simp only [Lit.toPolyExpr, Lit.evalBool, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨fun b => by unfold boolToBitZ; cases hb : b v <;> simp [hb], fun t ht => ?_, by simp⟩
    rcases List.mem_cons.mp ht with rfl | h2; (· simp); rw [List.mem_singleton] at h2; subst h2; simp
  · refine ⟨fun b => by unfold boolToBitZ; cases hb : b v <;> simp [hb], fun t ht => ?_, by simp⟩
    rw [List.mem_singleton] at ht; subst ht; simp
/-- Standard literal decision list on `{0, 1}^n` with `rules` and fallback `defaultOut`. -/
structure LitDL (n : ℕ) where
  rules : List (Lit n × Bool)
  defaultOut : Bool
/-- Evaluate a list of literal rules with fallback `defOut` on `x : Fin n → Bool`. -/
def LitDL.evalRules {n : ℕ} : List (Lit n × Bool) → Bool → (Fin n → Bool) → Bool
  | [], defOut, _ => defOut
  | (l, out) :: rs, defOut, x => if l.evalBool x then out else LitDL.evalRules rs defOut x
/-- Evaluate a `LitDL n` on `x : Fin n → Bool`. -/
def LitDL.eval {n : ℕ} (L : LitDL n) (x : Fin n → Bool) : Bool := LitDL.evalRules L.rules L.defaultOut x
/-- Convert `LitDL n` rules to `KS04ChebyshevAndDecisionListPTFCore.DLRule n`. -/
def LitDL.toKS04Rules {n : ℕ} (L : LitDL n) : List (PNP.KS04ChebyshevAndDecisionListPTFCore.DLRule n) :=
  L.rules.map fun r => ⟨r.1.evalBool, r.2⟩
/-- Exact semantic agreement between `LitDL.eval` and `KS04ChebyshevAndDecisionListPTFCore.DecisionList.eval`. -/
theorem LitDL.eval_eq_ks04 {n : ℕ} (L : LitDL n) (x : Fin n → Bool) :
    L.eval x = PNP.KS04ChebyshevAndDecisionListPTFCore.DecisionList.eval L.toKS04Rules L.defaultOut x := by
  rcases L with ⟨rules, defOut⟩; unfold LitDL.eval LitDL.toKS04Rules
  induction rules with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨l, out⟩
    simp only [LitDL.evalRules, List.map_cons, PNP.KS04ChebyshevAndDecisionListPTFCore.DecisionList.eval]
    cases l.evalBool x
    · exact ih
    · rfl
/-- Modified literal decision list `L : {0, 1}^n → {-1, 0, 1}` with default `0` (`PP22` §2). -/
abbrev ModLitDL (n : ℕ) := List (Lit n × ℤ)
/-- Validity predicate asserting every rule output of a `ModLitDL n` lies in `{-1, 1}`. -/
def IsValidModLitDL {n : ℕ} (L : ModLitDL n) : Prop := ∀ r ∈ L, r.2 = 1 ∨ r.2 = -1
/-- Evaluate a `ModLitDL n` on `x : Fin n → Bool` (returning `0` when no rule fires). -/
def ModLitDL.evalZ {n : ℕ} : ModLitDL n → (Fin n → Bool) → ℤ
  | [], _ => 0
  | (l, c) :: rs, x => if l.evalBool x then c else ModLitDL.evalZ rs x
/-- For a valid `ModLitDL n`, `evalZ L x` always takes values in `{1, -1, 0}`. -/
theorem modLitDL_evalZ_trichotomy {n : ℕ} {L : ModLitDL n} (hv : IsValidModLitDL L) (x : Fin n → Bool) :
    ModLitDL.evalZ L x = 1 ∨ ModLitDL.evalZ L x = -1 ∨ ModLitDL.evalZ L x = 0 := by
  induction L with
  | nil => exact Or.inr (Or.inr rfl)
  | cons r rs ih =>
    simp only [ModLitDL.evalZ]; split_ifs
    · rcases hv r List.mem_cons_self with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact ih fun r' hr' => hv r' (List.mem_cons_of_mem _ hr')
/-- For a valid `ModLitDL n`, `evalZ L x = 0` iff every rule literal evaluates to `false` on `x`. -/
theorem modLitDL_evalZ_eq_zero_iff {n : ℕ} {L : ModLitDL n} (hv : IsValidModLitDL L) (x : Fin n → Bool) :
    ModLitDL.evalZ L x = 0 ↔ ∀ r ∈ L, r.1.evalBool x = false := by
  induction L with
  | nil => simp [ModLitDL.evalZ]
  | cons r rs ih =>
    rcases r with ⟨l, c⟩; have hc_ne : c ≠ 0 := by rcases hv (l, c) List.mem_cons_self with h | h <;> omega
    have htail : IsValidModLitDL rs := fun r' hr' => hv r' (List.mem_cons_of_mem _ hr')
    simp only [ModLitDL.evalZ, List.mem_cons, forall_eq_or_imp]; cases hl : l.evalBool x
    · simp [ih htail]
    · simp [hc_ne]
private def canonLitAux {n : ℕ} (seen : Fin n → Option Bool) : List (Lit n × Bool) → Bool → List (Lit n × Bool) × Bool
  | [], defOut => ([], defOut)
  | ((v, pol), out) :: rs, defOut => match seen v with
    | none => let res := canonLitAux (Function.update seen v (some pol)) rs defOut; (((v, pol), out) :: res.1, res.2)
    | some pol' => if pol == pol' then canonLitAux seen rs defOut else ([], out)
/-- Canonicalize a `LitDL n` by eliminating repeated/complementary literals (`≤ n` distinct-variable rules). -/
def canonLitDL {n : ℕ} (L : LitDL n) : LitDL n :=
  let res := canonLitAux (fun _ => none) L.rules L.defaultOut; ⟨res.1, res.2⟩
private theorem canonLitAux_spec {n : ℕ} : ∀ (rules : List (Lit n × Bool)) (seen : Fin n → Option Bool)
    (defOut : Bool), (∀ b : Fin n → Bool, (∀ v pol, seen v = some pol → Lit.evalBool (v, pol) b = false) →
      LitDL.evalRules (canonLitAux seen rules defOut).1 (canonLitAux seen rules defOut).2 b =
        LitDL.evalRules rules defOut b) ∧ ((canonLitAux seen rules defOut).1.map fun r => r.1.1).Nodup ∧
    (∀ r ∈ (canonLitAux seen rules defOut).1, seen r.1.1 = none)
  | [], _, _ => ⟨fun _ _ => rfl, List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h)⟩
  | ((v, pol), out) :: rs, seen, defOut => by
    unfold canonLitAux; cases hs : seen v with
    | none =>
      dsimp only; obtain ⟨hev, hnodup, hfresh⟩ := canonLitAux_spec rs (Function.update seen v (some pol)) defOut
      refine ⟨fun b hinv => ?_, List.nodup_cons.mpr ⟨fun hmem => ?_, hnodup⟩, fun r hr => ?_⟩
      · simp only [LitDL.evalRules]; cases hv : Lit.evalBool (v, pol) b
        · refine hev b fun w pw hupd => ?_
          by_cases hw : w = v
          · subst hw; rw [Function.update_self] at hupd; injection hupd with hpw; subst hpw; exact hv
          · rw [Function.update_of_ne hw] at hupd; exact hinv w pw hupd
        · rfl
      · obtain ⟨r, hr, hrv⟩ := List.mem_map.mp hmem
        have hnone := hfresh r hr; rw [hrv, Function.update_self] at hnone; simp at hnone
      · rcases List.mem_cons.mp hr with rfl | hmem
        · exact hs
        · have hnone := hfresh r hmem
          by_cases hw : r.1.1 = v
          · rw [hw, Function.update_self] at hnone; simp at hnone
          · rwa [Function.update_of_ne hw] at hnone
    | some pol' =>
      dsimp only; by_cases hpol : (pol == pol') = true
      · simp only [hpol, ↓reduceIte]; have hpeq : pol = pol' := beq_iff_eq.mp hpol; subst hpeq
        obtain ⟨hev, hnodup, hfresh⟩ := canonLitAux_spec rs seen defOut; refine ⟨fun b hinv => ?_, hnodup, hfresh⟩
        have hv : Lit.evalBool (v, pol) b = false := hinv v pol hs; rw [hev b hinv]; simp [LitDL.evalRules, hv]
      · have hpf : (pol == pol') = false := Bool.eq_false_iff.mpr hpol
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun b hinv => ?_, List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h)⟩
        have hv' : Lit.evalBool (v, pol') b = false := hinv v pol' hs
        have hv : Lit.evalBool (v, pol) b = true := by
          unfold Lit.evalBool at hv' ⊢; cases pol <;> cases pol' <;> simp_all
        simp [LitDL.evalRules, hv]
/-- `canonLitDL L` is extensionally equal to `L`, has `Nodup` rule variables, and length `≤ n`. -/
theorem canonLitDL_spec {n : ℕ} (L : LitDL n) : (∀ x : Fin n → Bool, (canonLitDL L).eval x = L.eval x) ∧
    ((canonLitDL L).rules.map fun r => r.1.1).Nodup ∧ (canonLitDL L).rules.length ≤ n := by
  obtain ⟨hev, hnodup, _⟩ := canonLitAux_spec L.rules (fun _ => none) L.defaultOut
  refine ⟨fun x => hev x fun _ _ h => by simp at h, hnodup, ?_⟩
  unfold canonLitDL; simpa [Fintype.card_fin] using hnodup.length_le_card
private def canonModAux {n : ℕ} (seen : Fin n → Option Bool) : ModLitDL n → ModLitDL n
  | [] => []
  | ((v, pol), c) :: rs => match seen v with
    | none => ((v, pol), c) :: canonModAux (Function.update seen v (some pol)) rs
    | some pol' => if pol == pol' then canonModAux seen rs else [((v, pol), c)]
/-- Canonicalize a `ModLitDL n` so every strict prefix before any rule has `Nodup` variables (`[PP22-E5]`). -/
def canonModLitDL {n : ℕ} (L : ModLitDL n) : ModLitDL n := canonModAux (fun _ => none) L
private theorem canonModAux_spec {n : ℕ} : ∀ (L : ModLitDL n) (seen : Fin n → Option Bool),
    (∀ b : Fin n → Bool, (∀ v pol, seen v = some pol → Lit.evalBool (v, pol) b = false) →
      ModLitDL.evalZ (canonModAux seen L) b = ModLitDL.evalZ L b) ∧
    (∀ r ∈ canonModAux seen L, r ∈ L) ∧ (∀ i < (canonModAux seen L).length,
      (((canonModAux seen L).take i).map fun r => r.1.1).Nodup ∧ ∀ r ∈ (canonModAux seen L).take i, seen r.1.1 = none)
  | [], _ => ⟨fun _ _ => rfl, fun _ h => h, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | ((v, pol), c) :: rs, seen => by
    unfold canonModAux; cases hs : seen v with
    | none =>
      dsimp only; obtain ⟨hev, hsub, hpref⟩ := canonModAux_spec rs (Function.update seen v (some pol))
      refine ⟨fun b hinv => ?_, fun r hr => ?_, fun i hi => ?_⟩
      · simp only [ModLitDL.evalZ]; cases hv : Lit.evalBool (v, pol) b
        · refine hev b fun w pw hupd => ?_
          by_cases hw : w = v
          · subst hw; rw [Function.update_self] at hupd; injection hupd with hpw; subst hpw; exact hv
          · rw [Function.update_of_ne hw] at hupd; exact hinv w pw hupd
        · rfl
      · rcases List.mem_cons.mp hr with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub r hmem)
      · rcases i with _ | j
        · simp
        · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          obtain ⟨hnod, hfr⟩ := hpref j hi; simp only [List.take_succ_cons, List.map_cons]
          refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnod⟩, fun r hr => ?_⟩
          · obtain ⟨r, hr, hrv⟩ := List.mem_map.mp hmem
            have hnone := hfr r hr; rw [hrv, Function.update_self] at hnone; simp at hnone
          · rcases List.mem_cons.mp hr with rfl | hmem
            · exact hs
            · have hnone := hfr r hmem
              by_cases hw : r.1.1 = v
              · rw [hw, Function.update_self] at hnone; simp at hnone
              · rwa [Function.update_of_ne hw] at hnone
    | some pol' =>
      dsimp only; by_cases hpol : (pol == pol') = true
      · simp only [hpol, ↓reduceIte]; have hpeq : pol = pol' := beq_iff_eq.mp hpol; subst hpeq
        obtain ⟨hev, hsub, hpref⟩ := canonModAux_spec rs seen
        refine ⟨fun b hinv => ?_, fun r hr => List.mem_cons_of_mem _ (hsub r hr), hpref⟩
        have hv : Lit.evalBool (v, pol) b = false := hinv v pol hs; rw [hev b hinv]; simp [ModLitDL.evalZ, hv]
      · have hpf : (pol == pol') = false := Bool.eq_false_iff.mpr hpol
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]; refine ⟨fun b hinv => ?_, fun r hr => ?_, fun i hi => ?_⟩
        · have hv' : Lit.evalBool (v, pol') b = false := hinv v pol' hs
          have hv : Lit.evalBool (v, pol) b = true := by
            unfold Lit.evalBool at hv' ⊢; cases pol <;> cases pol' <;> simp_all
          simp [ModLitDL.evalZ, hv]
        · rw [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self
        · simp only [List.length_singleton] at hi; have hi0 : i = 0 := by omega
          subst hi0; simp
/-- `canonModLitDL L` preserves `evalZ`, validity, strict-prefix `Nodup` variables, and length `≤ n + 1`. -/
theorem canonModLitDL_spec {n : ℕ} (L : ModLitDL n) :
    (∀ x : Fin n → Bool, ModLitDL.evalZ (canonModLitDL L) x = ModLitDL.evalZ L x) ∧
    (IsValidModLitDL L → IsValidModLitDL (canonModLitDL L)) ∧ (∀ r ∈ canonModLitDL L, r ∈ L) ∧
    (∀ i < (canonModLitDL L).length, (((canonModLitDL L).take i).map fun r => r.1.1).Nodup) ∧
    (canonModLitDL L).length ≤ n + 1 := by
  obtain ⟨hev, hsub, hpref⟩ := canonModAux_spec L (fun _ => none)
  refine ⟨fun x => hev x fun _ _ h => by simp at h, fun hv r hr => hv r (hsub r hr),
    hsub, fun i hi => (hpref i hi).1, ?_⟩
  unfold canonModLitDL; rcases hlen : (canonModAux (fun _ => none) L).length with _ | m
  · omega
  · have hnod := (hpref m (by omega)).1; have hle := hnod.length_le_card
    rw [List.length_map, Fintype.card_fin, List.length_take] at hle; omega

/-! ## Section 3: `[PP22-E3]` Refutation, Parametric Approximant, `PP22` Theorem 4 & Corollary 1 -/

/-- Explicit `n`-variable linear sum `∑_{v < n} x_v` illustrating `O(n)` weight blowup under `n`-padding. -/
def fullVarSumPoly (n : ℕ) : PolyExpr n := (List.finRange n).map fun v => (1, [v])
/-- **`[PP22-E3]` Refutation (`pp22_e3_published_A_i_refutation`):** An `n`-padded linear form `A_i` of weight `n`
  satisfies `PolyExpr.weight (A_i^2) ≥ n^2`, exceeding `(6 h)^3 = 1728` at `h = 2, n = 200`. -/
theorem pp22_e3_published_A_i_refutation :
    PolyExpr.weight (fullVarSumPoly 200) = 200 ∧ (6 * 2) ^ 3 < (PolyExpr.weight (fullVarSumPoly 200)) ^ 2 := by
  have hw : ∀ k (l : List (Fin k)), PolyExpr.weight (l.map fun v => ((1 : ℤ), [v])) = l.length := fun k l => by
    induction l with | nil => rfl | cons v vs ih => simp [PolyExpr.weight_cons, ih]; omega
  have h200 : PolyExpr.weight (fullVarSumPoly 200) = 200 := (by unfold fullVarSumPoly; rw [hw, List.length_finRange])
  exact ⟨h200, by rw [h200]; norm_num⟩
/-- Recursive integer polynomial accumulator for `ModLitDL` approximation (`PP22` Theorems 4 & 7). -/
def modDLTermsAux {n : ℕ} (U : ℤ[X]) (D_U : ℕ) : PolyExpr n → ModLitDL n → PolyExpr n
  | _, [] => []
  | acc, (l, c) :: rs => PolyExpr.smul c (PolyExpr.mul l.toPolyExpr (evalUnivarPolyExpr U D_U acc)) ++
      modDLTermsAux U D_U (acc ++ PolyExpr.smul 3 l.toPolyExpr) rs
/-- Degree parameter `D_U(N, ε)` of the univariate interval polynomial `P_{N, 2, ε/2}`. -/
def modDLUnivarDeg (N : ℕ) (ε : ℚ) : ℕ :=
  (2 + pp22TaylorDeg 2 (ε / 2)) * Nat.sqrt (2 * N) + 20 * pp22BernsteinBlocks 2 (ε / 2) * ceilSqrt N
/-- Cleared integer `PolyExpr n` representing `C_{N, 2, ε/2} · p(x)` for a `ModLitDL n`. -/
def modLitDLClearedPoly {n : ℕ} (N : ℕ) (ε : ℚ) (L : ModLitDL n) : PolyExpr n :=
  modDLTermsAux (pp22IntervalClearedZ N 2 (ε / 2)) (modDLUnivarDeg N ε) [] L
/-- Rational `QPolyExpr n` `ε`-approximating `L : ModLitDL n` (`PP22` Theorems 4 & 7). -/
def modLitDLApproxQPoly {n : ℕ} (N : ℕ) (ε : ℚ) (L : ModLitDL n) : QPolyExpr n :=
  QPolyExpr.smul (1 / (pp22ClearConst N 2 (ε / 2) : ℚ)) (polyExprToQ (modLitDLClearedPoly N ε L))
/-- Inductive firing-count guard asserting `3 · k_fired ≤ N` at every firing rule of `L` on `b`. -/
def PrefixFiresBound {n : ℕ} (N : ℕ) : ℕ → ModLitDL n → (Fin n → Bool) → Prop
  | _, [], _ => True
  | k, (l, _) :: rs, b =>
    (l.evalBool b = true → 3 * k ≤ N) ∧ PrefixFiresBound N (if l.evalBool b then k + 1 else k) rs b
private def invSqTailPot (k : ℕ) : ℚ := if k ≤ 1 then 2 else 1 / ((k - 1 : ℕ) : ℚ)
private theorem invSqTailPot_nonneg (k : ℕ) : 0 ≤ invSqTailPot k := by unfold invSqTailPot; split_ifs <;> positivity
private theorem invSqTailPot_step {k : ℕ} (hk : 1 ≤ k) : 1 / (k : ℚ) ^ 2 + invSqTailPot (k + 1) ≤ invSqTailPot k := by
  by_cases hk1 : k = 1
  · subst hk1; norm_num [invSqTailPot]
  · have hnot1 : ¬ k ≤ 1 := (by omega)
    have hnot2 : ¬ k + 1 ≤ 1 := (by omega)
    have h1 : invSqTailPot k = 1 / ((k - 1 : ℕ) : ℚ) := (by simp [invSqTailPot, hnot1])
    have h2 : invSqTailPot (k + 1) = 1 / (k : ℚ) := (by simp [invSqTailPot, hnot2])
    rw [h1, h2]; have hpos1 : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hposk : (0 : ℚ) < (k : ℚ) := (by exact_mod_cast (by omega : 0 < k))
    have hksub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := (by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one])
    rw [hksub] at hpos1 ⊢
    have hdiff : 1 / ((k : ℚ) - 1) - 1 / (k : ℚ) = 1 / (((k : ℚ) - 1) * (k : ℚ)) := by
      field_simp [hpos1.ne', hposk.ne']; ring
    have hle : 1 / (k : ℚ) ^ 2 ≤ 1 / (((k : ℚ) - 1) * (k : ℚ)) :=
      one_div_le_one_div_of_le (mul_pos hpos1 hposk) (by nlinarith)
    linarith
/-- Parametric approximation and clearing theorem powering both `PP22` Theorem 4 (`N = 3 h`) and Theorem 7 (`N = 6
  k`). -/
theorem modLitDL_parametric_approx {n : ℕ} (N : ℕ) {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (L : ModLitDL n) (hvalid : IsValidModLitDL L) :
    let D_U := modDLUnivarDeg N ε; let C₀ := pp22ClearConst N 2 (ε / 2)
    let pQ := modLitDLApproxQPoly N ε L; let pZ := modLitDLClearedPoly N ε L
    (∀ b : Fin n → Bool, PrefixFiresBound N 0 L b →
      |QPolyExpr.eval pQ (boolToBitZ b) - (ModLitDL.evalZ L b : ℚ)| ≤ (11 / 18 : ℚ) * ε) ∧
    (∀ b : Fin n → Bool, (∀ r ∈ L, r.1.evalBool b = false) →
      PolyExpr.eval pZ (boolToBitZ b) = 0 ∧ QPolyExpr.eval pQ (boolToBitZ b) = 0) ∧
    (∀ x : Fin n → ℤ, (PolyExpr.eval pZ x : ℚ) = (C₀ : ℚ) * QPolyExpr.eval pQ x) ∧
    PolyExpr.HasDegBound pZ (1 + D_U) ∧ QPolyExpr.HasDegBound pQ (1 + D_U) ∧ PolyExpr.weight pZ ≤
      2 * L.length * polyWeightZ (pp22IntervalClearedZ N 2 (ε / 2)) * (max 1 (6 * L.length)) ^ D_U ∧
    QPolyExpr.weight pQ ≤ 2 * (L.length : ℚ) * polyWeightQ (pp22IntervalPolyQ N 2 (ε / 2)) *
        ((max 1 (6 * L.length) : ℕ) : ℚ) ^ D_U := by
  dsimp only; set U := pp22IntervalClearedZ N 2 (ε / 2); set P := pp22IntervalPolyQ N 2 (ε / 2)
  set D_U := modDLUnivarDeg N ε; set C₀ := pp22ClearConst N 2 (ε / 2); have hε2_pos : 0 < ε / 2 := by linarith
  have hε2_half : ε / 2 < 1 / 2 := (by linarith)
  have hC₀_pos : (0 : ℚ) < (C₀ : ℚ) := (by exact_mod_cast pp22ClearConst_pos N 2 (ε / 2))
  have hU_deg : U.natDegree ≤ D_U := pp22IntervalClearedZ_natDegree_le N 2 hε2_pos hε2_half
  obtain ⟨hP_01, _, hP_2N, _, _⟩ := pp22_thm_3_rational_interval_approx N 2 hε2_pos hε2_half
  have hU_to_P : ∀ z : ℤ, ((U.eval z : ℤ) : ℚ) / (C₀ : ℚ) = P.eval (z : ℚ) := fun z => by
    have hmap := congrArg (fun Q : ℚ[X] => Q.eval (z : ℚ)) (pp22ClearConst_mul_intervalPolyQ N 2 (ε / 2))
    simp only [eval_mul, eval_C] at hmap; rw [eval_map_i2q_int] at hmap
    rw [div_eq_iff hC₀_pos.ne', mul_comm]; exact hmap.symm
  have hdeg_wt : ∀ (rs : ModLitDL n) (acc : PolyExpr n) (j : ℕ), IsValidModLitDL rs →
      PolyExpr.HasDegBound acc 1 → PolyExpr.weight acc ≤ 6 * j → j + rs.length ≤ L.length →
      PolyExpr.HasDegBound (modDLTermsAux U D_U acc rs) (1 + D_U) ∧ PolyExpr.weight (modDLTermsAux U D_U acc rs) ≤
        2 * rs.length * polyWeightZ U * (max 1 (6 * L.length)) ^ D_U := fun rs => by
    induction rs with
    | nil => intro _ _ _ _ _ _; exact ⟨fun _ h => False.elim (List.not_mem_nil h), by simp [modDLTermsAux]⟩
    | cons r tail ih =>
      rcases r with ⟨l, c⟩; intro acc j hrs_v hacc_deg hacc_wt hj_len
      obtain ⟨_, hl_deg, hl_wt⟩ := lit_toPolyExpr_spec l
      obtain ⟨_, hev_deg, hev_wt⟩ := evalUnivarPolyExpr_spec hU_deg hacc_deg
      have hacc'_deg : PolyExpr.HasDegBound (acc ++ PolyExpr.smul 3 l.toPolyExpr) 1 :=
        polyExpr_deg_append hacc_deg (polyExpr_smul_deg 3 hl_deg)
      have hacc'_wt : PolyExpr.weight (acc ++ PolyExpr.smul 3 l.toPolyExpr) ≤ 6 * (j + 1) := by
        rw [polyExpr_weight_append, polyExpr_smul_weight]; change _ + 3 * _ ≤ _; omega
      have htail_v : IsValidModLitDL tail := fun r' hr' => hrs_v r' (List.mem_cons_of_mem _ hr')
      obtain ⟨ht_deg, ht_wt⟩ := ih _ (j + 1) htail_v hacc'_deg hacc'_wt (by simp at hj_len; omega)
      have hhead_deg : PolyExpr.HasDegBound
          (PolyExpr.smul c (PolyExpr.mul l.toPolyExpr (evalUnivarPolyExpr U D_U acc))) (1 + D_U) :=
        polyExpr_smul_deg c (by simpa [Nat.mul_one] using PolyExpr.mul_deg hl_deg hev_deg)
      refine ⟨polyExpr_deg_append hhead_deg ht_deg, ?_⟩
      rw [modDLTermsAux, polyExpr_weight_append, List.length_cons,
        show 2 * (tail.length + 1) * polyWeightZ U * (max 1 (6 * L.length)) ^ D_U =
          2 * polyWeightZ U * (max 1 (6 * L.length)) ^ D_U +
            2 * tail.length * polyWeightZ U * (max 1 (6 * L.length)) ^ D_U by ring]
      refine Nat.add_le_add ?_ ht_wt
      rw [polyExpr_smul_weight]
      have hc_eq : c.natAbs = 1 := by rcases hrs_v (l, c) List.mem_cons_self with h | h <;> dsimp at h <;> simp [h]
      rw [hc_eq, one_mul]; refine (polyExpr_mul_weight_le _ _).trans ?_
      have hacc_le : max 1 (PolyExpr.weight acc) ≤ max 1 (6 * L.length) :=
        max_le_max (le_refl 1) (hacc_wt.trans (by simp at hj_len; omega))
      exact (Nat.mul_le_mul hl_wt hev_wt).trans
        ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hacc_le D_U))).trans_eq (by ring))
  have hzero : ∀ (rs : ModLitDL n) (acc : PolyExpr n) (b : Fin n → Bool), (∀ r ∈ rs, r.1.evalBool b = false) →
      PolyExpr.eval (modDLTermsAux U D_U acc rs) (boolToBitZ b) = 0 := fun rs => by
    induction rs with
    | nil => intro _ _ _; rfl
    | cons r tail ih =>
      rcases r with ⟨l, c⟩; intro acc b hall
      have hlv : PolyExpr.eval l.toPolyExpr (boolToBitZ b) = 0 := by
        rw [(lit_toPolyExpr_spec l).1 b, hall (l, c) List.mem_cons_self]; rfl
      rw [modDLTermsAux, polyExpr_eval_append, polyExpr_smul_eval, PolyExpr.mul_eval, hlv, zero_mul, mul_zero, zero_add]
      exact ih _ b fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')
  have htail_err : ∀ (rs : ModLitDL n) (acc : PolyExpr n) (k : ℕ) (b : Fin n → Bool),
      IsValidModLitDL rs → 1 ≤ k → PolyExpr.HasDegBound acc 1 →
      PolyExpr.eval acc (boolToBitZ b) = 3 * (k : ℤ) → PrefixFiresBound N k rs b →
      |(PolyExpr.eval (modDLTermsAux U D_U acc rs) (boolToBitZ b) : ℚ) / (C₀ : ℚ)| ≤
        (ε / 18) * invSqTailPot k := fun rs => by
    induction rs with
    | nil =>
      intro _ k _ _ _ _ _ _; simp only [modDLTermsAux, PolyExpr.eval_nil, Int.cast_zero, zero_div, abs_zero]
      exact mul_nonneg (by positivity) (invSqTailPot_nonneg k)
    | cons r tail ih =>
      rcases r with ⟨l, c⟩; intro acc k b hrs_v hk1 hacc_deg hacc_ev hpref
      obtain ⟨hl_ev, hl_deg, _⟩ := lit_toPolyExpr_spec l
      have hacc'_deg : PolyExpr.HasDegBound (acc ++ PolyExpr.smul 3 l.toPolyExpr) 1 :=
        polyExpr_deg_append hacc_deg (polyExpr_smul_deg 3 hl_deg)
      have htail_v : IsValidModLitDL tail := fun r' hr' => hrs_v r' (List.mem_cons_of_mem _ hr')
      rw [modDLTermsAux, polyExpr_eval_append, polyExpr_smul_eval, PolyExpr.mul_eval, hl_ev b,
        (evalUnivarPolyExpr_spec hU_deg hacc_deg).1 (boolToBitZ b)]
      cases hlb : l.evalBool b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, zero_add]
        have hacc'_ev : PolyExpr.eval (acc ++ PolyExpr.smul 3 l.toPolyExpr) (boolToBitZ b) = 3 * (k : ℤ) := by
          rw [polyExpr_eval_append, hacc_ev, polyExpr_smul_eval, hl_ev b, hlb]; simp
        exact ih _ k b htail_v hk1 hacc'_deg hacc'_ev (by simpa [PrefixFiresBound, hlb] using hpref.2)
      · simp only [↓reduceIte, one_mul]
        have h3kN : 3 * k ≤ N := hpref.1 hlb
        have hacc'_ev : PolyExpr.eval (acc ++ PolyExpr.smul 3 l.toPolyExpr) (boolToBitZ b) = 3 * ((k + 1 : ℕ) : ℤ) := by
          rw [polyExpr_eval_append, hacc_ev, polyExpr_smul_eval, hl_ev b, hlb]; simp; omega
        have hih := ih _ (k + 1) b htail_v (by omega) hacc'_deg hacc'_ev
          (by simpa [PrefixFiresBound, hlb] using hpref.2)
        have hc_abs : |(c : ℚ)| = 1 := by
          rcases hrs_v (l, c) List.mem_cons_self with h | h <;> dsimp at h <;> simp [h]
        have hhead_bnd : |((c * U.eval (PolyExpr.eval acc (boolToBitZ b)) : ℤ) : ℚ) / (C₀ : ℚ)| ≤
            (ε / 18) * (1 / (k : ℚ) ^ 2) := by
          rw [Int.cast_mul, mul_div_assoc, abs_mul, hc_abs, one_mul, hU_to_P, hacc_ev]
          have h2z : (2 : ℤ) ≤ 3 * (k : ℤ) := (by omega); have hNz : 3 * (k : ℤ) ≤ (N : ℤ) := (by omega)
          have ht2 : (2 : ℚ) ≤ ((3 * (k : ℤ) : ℤ) : ℚ) := (by exact_mod_cast h2z)
          have htN : ((3 * (k : ℤ) : ℤ) : ℚ) ≤ (N : ℚ) := (by exact_mod_cast hNz)
          refine (hP_2N _ ht2 htN).trans (le_of_eq ?_)
          have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hkq]; ring
        rw [Int.cast_add, add_div]; refine (abs_add_le _ _).trans ((add_le_add hhead_bnd hih).trans ?_)
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (invSqTailPot_step hk1) (by positivity)
  have hmain_err : ∀ (rs : ModLitDL n) (acc : PolyExpr n) (b : Fin n → Bool),
      IsValidModLitDL rs → PolyExpr.HasDegBound acc 1 →
      PolyExpr.eval acc (boolToBitZ b) = 0 → PrefixFiresBound N 0 rs b →
      |(PolyExpr.eval (modDLTermsAux U D_U acc rs) (boolToBitZ b) : ℚ) / (C₀ : ℚ) -
        (ModLitDL.evalZ rs b : ℚ)| ≤ (11 / 18 : ℚ) * ε := fun rs => by
    induction rs with
    | nil =>
      intro _ _ _ _ _ _; simp only [modDLTermsAux, ModLitDL.evalZ, PolyExpr.eval_nil,
        Int.cast_zero, zero_div, sub_zero, abs_zero]; positivity
    | cons r tail ih =>
      rcases r with ⟨l, c⟩; intro acc b hrs_v hacc_deg hacc_ev hpref
      obtain ⟨hl_ev, hl_deg, _⟩ := lit_toPolyExpr_spec l
      have hacc'_deg : PolyExpr.HasDegBound (acc ++ PolyExpr.smul 3 l.toPolyExpr) 1 :=
        polyExpr_deg_append hacc_deg (polyExpr_smul_deg 3 hl_deg)
      have htail_v : IsValidModLitDL tail := fun r' hr' => hrs_v r' (List.mem_cons_of_mem _ hr')
      rw [modDLTermsAux, polyExpr_eval_append, polyExpr_smul_eval, PolyExpr.mul_eval, hl_ev b,
        (evalUnivarPolyExpr_spec hU_deg hacc_deg).1 (boolToBitZ b), ModLitDL.evalZ]
      cases hlb : l.evalBool b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, zero_add]
        have hacc'_ev : PolyExpr.eval (acc ++ PolyExpr.smul 3 l.toPolyExpr) (boolToBitZ b) = 0 := by
          rw [polyExpr_eval_append, hacc_ev, polyExpr_smul_eval, hl_ev b, hlb]; simp
        exact ih _ b htail_v hacc'_deg hacc'_ev (by simpa [PrefixFiresBound, hlb] using hpref.2)
      · simp only [↓reduceIte, one_mul]
        have hacc'_ev : PolyExpr.eval (acc ++ PolyExpr.smul 3 l.toPolyExpr) (boolToBitZ b) = 3 * (1 : ℤ) := by
          rw [polyExpr_eval_append, hacc_ev, polyExpr_smul_eval, hl_ev b, hlb]; simp
        have htail := htail_err tail _ 1 b htail_v (le_refl 1) hacc'_deg hacc'_ev
          (by simpa [PrefixFiresBound, hlb] using hpref.2)
        rw [show invSqTailPot 1 = 2 from rfl] at htail
        have hc_abs : |(c : ℚ)| = 1 := by
          rcases hrs_v (l, c) List.mem_cons_self with h | h <;> dsimp at h <;> simp [h]
        have hhead : |((c * U.eval (PolyExpr.eval acc (boolToBitZ b)) : ℤ) : ℚ) / (C₀ : ℚ) - (c : ℚ)| ≤ ε / 2 := by
          rw [Int.cast_mul, mul_div_assoc, hU_to_P, hacc_ev, Int.cast_zero,
            show (c : ℚ) * P.eval 0 - (c : ℚ) = (c : ℚ) * (P.eval 0 - 1) by ring, abs_mul, hc_abs, one_mul]
          exact hP_01 0 (le_refl 0) (by norm_num)
        set E1 : ℚ := ((c * U.eval (PolyExpr.eval acc (boolToBitZ b)) : ℤ) : ℚ) / (C₀ : ℚ)
        set E2 : ℚ :=
          (PolyExpr.eval (modDLTermsAux U D_U (acc ++ PolyExpr.smul 3 l.toPolyExpr) tail) (boolToBitZ b) : ℚ) / (C₀ : ℚ)
        rw [Int.cast_add, add_div, show E1 + E2 - (c : ℚ) = (E1 - (c : ℚ)) + E2 by ring]
        linarith [abs_add_le (E1 - (c : ℚ)) E2]
  have hnil_deg : PolyExpr.HasDegBound ([] : PolyExpr n) 1 := fun _ h => False.elim (List.not_mem_nil h)
  obtain ⟨hpZ_deg, hpZ_wt⟩ := hdeg_wt L [] 0 hvalid hnil_deg (by simp) (by simp)
  have heval_rel : ∀ x : Fin n → ℤ, QPolyExpr.eval (modLitDLApproxQPoly N ε L) x =
        (PolyExpr.eval (modLitDLClearedPoly N ε L) x : ℚ) / (C₀ : ℚ) := fun x => by
    unfold modLitDLApproxQPoly; rw [qPolyExpr_smul_eval, polyExprToQ_eval, one_div_mul_eq_div]
  refine ⟨fun b hb => ?_, fun b hall => ?_, fun x => ?_, hpZ_deg,
    qPolyExpr_smul_deg _ (polyExprToQ_deg hpZ_deg), hpZ_wt, ?_⟩
  · rw [heval_rel]; exact hmain_err L [] b hvalid hnil_deg rfl hb
  · have hz : PolyExpr.eval (modLitDLClearedPoly N ε L) (boolToBitZ b) = 0 := hzero L [] b hall
    exact ⟨hz, by rw [heval_rel, hz]; simp⟩
  · rw [heval_rel, mul_div_cancel₀ _ hC₀_pos.ne']
  · unfold modLitDLApproxQPoly
    rw [qPolyExpr_smul_weight, polyExprToQ_weight, abs_of_pos (one_div_pos.mpr hC₀_pos)]
    have hwt_q : (PolyExpr.weight (modLitDLClearedPoly N ε L) : ℚ) ≤
        2 * (L.length : ℚ) * (polyWeightZ U : ℚ) * ((max 1 (6 * L.length) : ℕ) : ℚ) ^ D_U := by
      exact_mod_cast hpZ_wt
    refine (mul_le_mul_of_nonneg_left hwt_q (by positivity)).trans_eq ?_
    rw [polyWeightZ_pp22IntervalClearedZ_eq]; field_simp [hC₀_pos.ne']; ring
private theorem prefixFiresBound_of_length_le {n : ℕ} (N : ℕ) :
    ∀ (rs : ModLitDL n) (k : ℕ) (b : Fin n → Bool), 3 * (k + rs.length) ≤ N → PrefixFiresBound N k rs b
  | [], _, _, _ => trivial
  | (_, _) :: tail, k, b, hlen => by
    simp only [List.length_cons] at hlen; refine ⟨fun _ => by omega, ?_⟩
    split_ifs <;> exact prefixFiresBound_of_length_le N tail _ b (by omega)
/-- **`PP22` Theorem 4 (`pp22_thm_4_mod_dl_approx`):** Any modified decision list `L` of length `≤ h` on `{0, 1}^n`
  is `ε`-approximated (`0 < ε < 1`) by `p = modLitDLApproxQPoly (3 * h) ε L` of degree `1 + modDLUnivarDeg (3 * h) ε
  = O(log(1/ε) √h)` and weight `h^{O(log(1/ε) √h)}` (`[PP22-E3]`), with `p(0^n) = 0` when all literals in `L` are
  positive. -/
theorem pp22_thm_4_mod_dl_approx {n h : ℕ} (L : ModLitDL n) (hvalid : IsValidModLitDL L)
    (hlen : L.length ≤ h) {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let p := modLitDLApproxQPoly (3 * h) ε L; let D_U := modDLUnivarDeg (3 * h) ε
    (∀ b : Fin n → Bool, |QPolyExpr.eval p (boolToBitZ b) - (ModLitDL.evalZ L b : ℚ)| ≤ ε) ∧
    ((∀ r ∈ L, r.1.2 = true) → QPolyExpr.eval p (boolToBitZ (fun _ => false)) = 0) ∧
    QPolyExpr.HasDegBound p (1 + D_U) ∧ QPolyExpr.weight p ≤
      2 * (h : ℚ) * (2 : ℚ) ^ (7 * (2 + pp22TaylorDeg 2 (ε / 2)) * p1ChebDeg (3 * h) +
        120 * pp22BernsteinBlocks 2 (ε / 2) * ceilSqrt (3 * h)) * ((max 1 (6 * h) : ℕ) : ℚ) ^ D_U := by
  obtain ⟨herr, hzero, _, _, hdeg, _, hwt⟩ := modLitDL_parametric_approx (3 * h) hε0 hε1 L hvalid
  have hε2_0 : (0 : ℚ) < ε / 2 := (by linarith); have hε2_h : ε / 2 < 1 / 2 := (by linarith)
  refine ⟨fun b => (herr b (prefixFiresBound_of_length_le (3 * h) L 0 b (by omega))).trans (by linarith),
    fun hpos => (hzero (fun _ => false) fun r hr => by simp [Lit.evalBool, hpos r hr]).2, hdeg, ?_⟩
  have hP_wt := (pp22_thm_3_rational_interval_approx (3 * h) 2 hε2_0 hε2_h).2.2.2.2; refine hwt.trans ?_
  have hlen_q : (L.length : ℚ) ≤ (h : ℚ) := (by exact_mod_cast hlen)
  have hmax_q : ((max 1 (6 * L.length) : ℕ) : ℚ) ≤ ((max 1 (6 * h) : ℕ) : ℚ) := by
    exact_mod_cast max_le_max (le_refl 1) (by omega)
  exact mul_le_mul (mul_le_mul (by linarith) hP_wt (polyWeightQ_nonneg _) (by positivity))
    (pow_le_pow_left₀ (by positivity) hmax_q _) (by positivity) (by positivity)
/-- **`PP22` Corollary 1 (`pp22_cor_1_mod_dl_ptf`):** Clearing `ε = 1/100` in Theorem 4 yields an integer `PolyExpr
  n` `p = modLitDLClearedPoly (3 * h) (1 / 100) L` computing `ModLitDL.evalZ L` in sign (and vanishing identically
  where `ModLitDL.evalZ L b = 0`) with degree `O(√h)` and weight `h^{O(√h)}`. -/
theorem pp22_cor_1_mod_dl_ptf {n h : ℕ} (L : ModLitDL n) (hvalid : IsValidModLitDL L) (hlen : L.length ≤ h) :
    let p := modLitDLClearedPoly (3 * h) (1 / 100) L; let C₀ := pp22ClearConst (3 * h) 2 (1 / 200)
    let D_U := modDLUnivarDeg (3 * h) (1 / 100)
    0 < C₀ ∧ (∀ b : Fin n → Bool,
      (ModLitDL.evalZ L b = 1 → 99 * C₀ ≤ 100 * PolyExpr.eval p (boolToBitZ b) ∧ 1 ≤ PolyExpr.eval p (boolToBitZ b)) ∧
      (ModLitDL.evalZ L b = -1 → 100 * PolyExpr.eval p (boolToBitZ b) ≤ -(99 * C₀) ∧
        PolyExpr.eval p (boolToBitZ b) ≤ -1) ∧ (ModLitDL.evalZ L b = 0 → PolyExpr.eval p (boolToBitZ b) = 0) ∧
      100 * |PolyExpr.eval p (boolToBitZ b)| ≤ 101 * C₀) ∧
    PolyExpr.HasDegBound p (1 + D_U) ∧ PolyExpr.weight p ≤
      2 * h * polyWeightZ (pp22IntervalClearedZ (3 * h) 2 (1 / 200)) * (max 1 (6 * h)) ^ D_U := by
  dsimp only; set C₀ := pp22ClearConst (3 * h) 2 (1 / 200)
  have hC₀_pos : 0 < C₀ := pp22ClearConst_pos (3 * h) 2 (1 / 200)
  have h100 : ((1 / 100 : ℚ) / 2) = 1 / 200 := (by norm_num)
  obtain ⟨herr, hzero, hrel, hdeg, _, hwt, _⟩ :=
    modLitDL_parametric_approx (3 * h) (ε := 1 / 100) (by norm_num) (by norm_num) L hvalid
  rw [h100] at hrel hwt; refine ⟨hC₀_pos, fun b => ?_, hdeg, ?_⟩
  · have hb_err := herr b (prefixFiresBound_of_length_le (3 * h) L 0 b (by omega))
    have hscaled : |(PolyExpr.eval (modLitDLClearedPoly (3 * h) (1 / 100) L) (boolToBitZ b) : ℚ) -
        (C₀ : ℚ) * (ModLitDL.evalZ L b : ℚ)| ≤ (1 / 100 : ℚ) * (C₀ : ℚ) := by
      rw [hrel, ← mul_sub, abs_mul, abs_of_pos (by exact_mod_cast hC₀_pos : (0 : ℚ) < C₀), mul_comm (C₀ : ℚ)]
      exact mul_le_mul_of_nonneg_right (hb_err.trans (by norm_num)) (by exact_mod_cast hC₀_pos.le)
    obtain ⟨hlo_q, hhi_q⟩ := abs_le.mp hscaled
    have hlo_z : 100 * C₀ * ModLitDL.evalZ L b - C₀ ≤
        100 * PolyExpr.eval (modLitDLClearedPoly (3 * h) (1 / 100) L) (boolToBitZ b) := by
      exact_mod_cast (by linarith : (100 : ℚ) * (C₀ : ℚ) * (ModLitDL.evalZ L b : ℚ) - (C₀ : ℚ) ≤
        100 * (PolyExpr.eval (modLitDLClearedPoly (3 * h) (1 / 100) L) (boolToBitZ b) : ℚ))
    have hhi_z : 100 * PolyExpr.eval (modLitDLClearedPoly (3 * h) (1 / 100) L) (boolToBitZ b) ≤
        100 * C₀ * ModLitDL.evalZ L b + C₀ := by
      exact_mod_cast (by linarith :
        100 * (PolyExpr.eval (modLitDLClearedPoly (3 * h) (1 / 100) L) (boolToBitZ b) : ℚ) ≤
        (100 : ℚ) * (C₀ : ℚ) * (ModLitDL.evalZ L b : ℚ) + (C₀ : ℚ))
    refine ⟨fun h1 => ⟨by rw [h1] at hlo_z; omega, by rw [h1] at hlo_z; omega⟩,
      fun hm1 => ⟨by rw [hm1] at hhi_z; omega, by rw [hm1] at hhi_z; omega⟩,
      fun h0 => (hzero b ((modLitDL_evalZ_eq_zero_iff hvalid b).mp h0)).1, ?_⟩
    rw [show (100 : ℤ) = |(100 : ℤ)| by rfl, ← abs_mul, abs_le]
    rcases modLitDL_evalZ_trichotomy hvalid b with h1 | hm1 | h0
    · rw [h1] at hlo_z hhi_z; omega
    · rw [hm1] at hlo_z hhi_z; omega
    · rw [h0] at hlo_z hhi_z; omega
  · exact hwt.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlen))
      (Nat.pow_le_pow_left (max_le_max (le_refl 1) (by omega)) _))

/-! ## Section 4: `[PP22-E4]` Refutation & `PP22` Theorem 5 -/

/-- **`[PP22-E4]` Refutation (`pp22_e4_cor3_exponent_refutation`):** At `n = 64` (`n^{1/3} = 4`), setting `h = 4`
  yields `n / h = 16 > 4`, whereas `h = 16 = n^{2/3}` balances `n / h = 4 = √h`. -/
theorem pp22_e4_cor3_exponent_refutation : 64 / 4 = 16 ∧ 4 < 64 / 4 ∧ 64 / 16 = 4 ∧ Nat.sqrt 16 = 4 :=
  ⟨by omega, by omega, by omega,
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by omega))) (Nat.le_sqrt.mpr (by omega))⟩
private def chunkListAux {α : Type*} (h : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, l => l.take h :: chunkListAux h fuel (l.drop h)
/-- Partition a list into consecutive blocks of length at most `h`. -/
def chunkList {α : Type*} (h : ℕ) (l : List α) : List (List α) := chunkListAux h l.length l
private theorem chunkListAux_spec {α : Type*} {h : ℕ} (hh : 1 ≤ h) :
    ∀ (fuel : ℕ) (l : List α), l.length ≤ fuel → (chunkListAux h fuel l).flatten = l ∧
      (∀ B ∈ chunkListAux h fuel l, B.length ≤ h) ∧ (chunkListAux h fuel l).length ≤ l.length / h + 1
  | 0, l, hfuel => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst hl
    exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), Nat.zero_le _⟩
  | fuel + 1, [], _ => ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), Nat.zero_le _⟩
  | fuel + 1, x :: xs, hfuel => by
    unfold chunkListAux
    have hdrop_len : ((x :: xs).drop h).length ≤ fuel := by
      have := hh; simp only [List.length_drop, List.length_cons] at hfuel ⊢; omega
    obtain ⟨hflat, hlen_B, hcnt⟩ := chunkListAux_spec hh fuel ((x :: xs).drop h) hdrop_len
    refine ⟨by rw [List.flatten_cons, hflat, List.take_append_drop], fun B hB => ?_, ?_⟩
    · rcases List.mem_cons.mp hB with rfl | hmem
      · exact List.length_take_le h (x :: xs)
      · exact hlen_B B hmem
    · simp only [List.length_cons]
      by_cases hle : (x :: xs).length ≤ h
      · rw [List.drop_eq_nil_of_le hle] at hcnt ⊢
        have hnil : chunkListAux h fuel ([] : List α) = [] := (by cases fuel <;> rfl)
        rw [hnil]; simp
      · have hdiv : ((x :: xs).length - h) / h + 1 = (x :: xs).length / h := (Nat.div_eq_sub_div hh (by omega)).symm
        simp only [List.length_drop] at hcnt; have h1 := Nat.add_le_add_right hcnt 1
        simp only [List.length_cons] at hdiv h1 ⊢; omega
/-- Convert a block of `LitDL` rules into a `ModLitDL n` (`true ↦ 1, false ↦ -1`). -/
def blockToModDL {n : ℕ} (B : List (Lit n × Bool)) : ModLitDL n := B.map fun r => (r.1, if r.2 then 1 else -1)
private theorem blockToModDL_valid {n : ℕ} (B : List (Lit n × Bool)) : IsValidModLitDL (blockToModDL B) := by
  intro r hr; obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr; cases r'.2 <;> simp
private theorem litDL_evalRules_append {n : ℕ} (B rest : List (Lit n × Bool)) (defOut : Bool) (b : Fin n → Bool) :
    LitDL.evalRules (B ++ rest) defOut b = if ModLitDL.evalZ (blockToModDL B) b = 0 then LitDL.evalRules rest defOut b
      else decide (ModLitDL.evalZ (blockToModDL B) b = 1) := by
  induction B with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨l, out⟩; simp only [List.cons_append, LitDL.evalRules, blockToModDL, List.map_cons, ModLitDL.evalZ]
    cases hl : l.evalBool b
    · exact ih
    · cases out <;> simp
/-- Outer weighted combination `∑_i 3^{m - i} p_i(x) + C₀ · sgnZ(defOut)` across blocks (`PP22` Theorem 5). -/
def outerBlocksPoly {n : ℕ} (h : ℕ) : List (List (Lit n × Bool)) → Bool → PolyExpr n
  | [], defOut => [(pp22ClearConst (3 * h) 2 (1 / 200) * (if defOut then 1 else -1), [])]
  | B :: Bs, defOut =>
    PolyExpr.smul ((3 : ℤ) ^ (Bs.length + 1)) (modLitDLClearedPoly (3 * h) (1 / 100) (blockToModDL B)) ++
      outerBlocksPoly h Bs defOut
/-- Explicit PTF `PolyExpr n` for a `LitDL n` on `{0, 1}^n` with block size `h` (`PP22` Theorem 5). -/
def cubeLitDLPTF {n : ℕ} (h : ℕ) (L : LitDL n) : PolyExpr n :=
  let Lc := canonLitDL L; outerBlocksPoly h (chunkList h Lc.rules) Lc.defaultOut
/-- Explicit universal degree constant `O(1)` in `PP22` Theorem 5 (`d ≤ pp22DegConst * (⌊√h⌋ + 1)`). -/
def pp22DegConst : ℕ := 700000
/-- Explicit universal weight exponent constant `O(1)` in `PP22` Theorem 5. -/
def pp22WtConst : ℕ := 25000000
private theorem pp22_eps200_params_le : pp22TaylorDeg 2 (1 / 200) ≤ 140 ∧ pp22BernsteinBlocks 2 (1 / 200) ≤ 10640 := by
  have hceil : Nat.ceil (1 / (1 / 200 : ℚ)) = 200 := (by norm_num)
  have hlog : Nat.log 2 200 ≤ 7 := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by norm_num))
  have hL : pp22EpsBits (1 / 200) ≤ 10 := (by unfold pp22EpsBits; rw [hceil]; omega)
  refine ⟨by unfold pp22TaylorDeg; omega, ?_⟩
  unfold pp22BernsteinBlocks pp22TaylorDeg; omega
private theorem sqrt_6h_and_ceilSqrt_3h_le (h : ℕ) :
    Nat.sqrt (2 * (3 * h)) ≤ 3 * (Nat.sqrt h + 1) ∧ ceilSqrt (3 * h) ≤ 3 * (Nat.sqrt h + 1) := by
  have hlt : h < (Nat.sqrt h + 1) ^ 2 := (by simpa [sq] using Nat.lt_succ_sqrt h)
  have hs6 : Nat.sqrt (2 * (3 * h)) ≤ 3 * (Nat.sqrt h + 1) := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by nlinarith))
  have hs3 : Nat.sqrt (3 * h) ≤ 2 * (Nat.sqrt h + 1) := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by nlinarith))
  exact ⟨hs6, (ceilSqrt_le_sqrt_succ (3 * h)).trans (by omega)⟩
private theorem modDLUnivarDeg_100_le (h : ℕ) :
    1 + modDLUnivarDeg (3 * h) (1 / 100) ≤ pp22DegConst * (Nat.sqrt h + 1) := by
  have h100 : ((1 / 100 : ℚ) / 2) = 1 / 200 := (by norm_num)
  obtain ⟨hD, hr⟩ := pp22_eps200_params_le; obtain ⟨hs6, hcs3⟩ := sqrt_6h_and_ceilSqrt_3h_le h
  set S := Nat.sqrt h + 1; have hS1 : 1 ≤ S := Nat.succ_pos _
  have h1 : (2 + pp22TaylorDeg 2 (1 / 200)) * Nat.sqrt (2 * (3 * h)) ≤ 142 * (3 * S) := Nat.mul_le_mul (by omega) hs6
  have h2 : 20 * pp22BernsteinBlocks 2 (1 / 200) * ceilSqrt (3 * h) ≤ (20 * 10640) * (3 * S) :=
    Nat.mul_le_mul (by omega) hcs3
  unfold modDLUnivarDeg pp22DegConst; rw [h100]; omega
/-- **`PP22` Theorem 5 (`pp22_thm_5_cube_dl_ptf`):** Every literal decision list `L : LitDL n` on `{0, 1}^n` is
  computed for every block size `1 ≤ h` by `p = cubeLitDLPTF h L` (giving both `AlonVu.IsPTF` and `KS04.IsPTF`) of
  degree `≤ pp22DegConst * (⌊√h⌋ + 1) = O(√h)` and weight `≤ 2^{pp22WtConst * (n / h + (⌊√h⌋ + 1) * (⌊log₂ h⌋ + 1) +
  1)} = 2^{O(n/h + √h log h)}`. -/
theorem pp22_thm_5_cube_dl_ptf {n h : ℕ} (hh : 1 ≤ h) (L : LitDL n) :
    let d := 1 + modDLUnivarDeg (3 * h) (1 / 100); let p := cubeLitDLPTF h L
    d ≤ pp22DegConst * (Nat.sqrt h + 1) ∧ (∀ b : Fin n → Bool, (L.eval b = true → 1 ≤ PolyExpr.eval p (boolToBitZ b)) ∧
      (L.eval b = false → PolyExpr.eval p (boolToBitZ b) ≤ -1)) ∧
    PNP.AlonVuAndPodolskiiPTFWeightLB.IsPTF d IsBitVec (fun x => L.eval (bitVecToBool x)) p ∧
    PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF L.eval d ∧ PolyExpr.weight p ≤
      2 ^ (pp22WtConst * (n / h + (Nat.sqrt h + 1) * (Nat.log 2 h + 1) + 1)) := by
  dsimp only; set d := 1 + modDLUnivarDeg (3 * h) (1 / 100)
  set C₀ := pp22ClearConst (3 * h) 2 (1 / 200); have hC₀_pos : 0 < C₀ := pp22ClearConst_pos (3 * h) 2 (1 / 200)
  set Lc := canonLitDL L; obtain ⟨hLc_eq, _, hLc_len⟩ := canonLitDL_spec L
  obtain ⟨hflat, hB_len, hBs_cnt⟩ := chunkListAux_spec hh Lc.rules.length Lc.rules (le_refl _)
  set W_blk := 2 * h * polyWeightZ (pp22IntervalClearedZ (3 * h) 2 (1 / 200)) *
    (max 1 (6 * h)) ^ (modDLUnivarDeg (3 * h) (1 / 100))
  have houter : ∀ (blocks : List (List (Lit n × Bool))), (∀ B ∈ blocks, B.length ≤ h) →
      PolyExpr.HasDegBound (outerBlocksPoly h blocks Lc.defaultOut) d ∧ (∀ b : Fin n → Bool,
        |PolyExpr.eval (outerBlocksPoly h blocks Lc.defaultOut) (boolToBitZ b)| < 2 * C₀ * (3 : ℤ) ^ blocks.length ∧
        (LitDL.evalRules blocks.flatten Lc.defaultOut b = true →
          1 ≤ PolyExpr.eval (outerBlocksPoly h blocks Lc.defaultOut) (boolToBitZ b)) ∧
        (LitDL.evalRules blocks.flatten Lc.defaultOut b = false →
          PolyExpr.eval (outerBlocksPoly h blocks Lc.defaultOut) (boolToBitZ b) ≤ -1)) ∧
      PolyExpr.weight (outerBlocksPoly h blocks Lc.defaultOut) ≤
        C₀.natAbs + blocks.length * 3 ^ blocks.length * W_blk := fun blocks => by
    induction blocks with
    | nil =>
      intro _; refine ⟨fun t ht => ?_, fun b => ?_, ?_⟩
      · simp only [outerBlocksPoly, List.mem_singleton] at ht; subst ht; simp
      · unfold outerBlocksPoly; rw [show pp22ClearConst (3 * h) 2 (1 / 200) = C₀ from rfl]
        simp only [PolyExpr.eval_cons, List.map_nil, List.prod_nil, mul_one,
          PolyExpr.eval_nil, add_zero, List.length_nil, pow_zero, List.flatten_nil, LitDL.evalRules]
        cases Lc.defaultOut
        · rw [show (if false = true then (1 : ℤ) else -1) = -1 from rfl, mul_neg, mul_one, abs_neg, abs_of_pos hC₀_pos]
          exact ⟨by omega, fun h => Bool.noConfusion h, fun _ => by omega⟩
        · rw [show (if true = true then (1 : ℤ) else -1) = 1 from rfl, mul_one, abs_of_pos hC₀_pos]
          exact ⟨by omega, fun _ => by omega, fun h => Bool.noConfusion h⟩
      · unfold outerBlocksPoly; rw [show pp22ClearConst (3 * h) 2 (1 / 200) = C₀ from rfl]; cases Lc.defaultOut <;> simp
    | cons B rest ih =>
      intro hlen_all; have hB_le : B.length ≤ h := hlen_all B List.mem_cons_self
      obtain ⟨ih_deg, ih_ev, ih_wt⟩ := ih fun B' hB' => hlen_all B' (List.mem_cons_of_mem _ hB')
      obtain ⟨_, hcor_ev, hcor_deg, hcor_wt⟩ :=
        pp22_cor_1_mod_dl_ptf (blockToModDL B) (blockToModDL_valid B) (by simpa [blockToModDL] using hB_le)
      refine ⟨polyExpr_deg_append (polyExpr_smul_deg _ hcor_deg) ih_deg, fun b => ?_, ?_⟩
      · obtain ⟨hrest_abs, hrest_t, hrest_f⟩ := ih_ev b
        obtain ⟨h1, hm1, h0, habs_B⟩ := hcor_ev b
        rw [List.flatten_cons, litDL_evalRules_append, outerBlocksPoly, polyExpr_eval_append,
          polyExpr_smul_eval, List.length_cons]
        set pB := PolyExpr.eval (modLitDLClearedPoly (3 * h) (1 / 100) (blockToModDL B)) (boolToBitZ b)
        set pR := PolyExpr.eval (outerBlocksPoly h rest Lc.defaultOut) (boolToBitZ b)
        have hpow_pos : (0 : ℤ) < (3 : ℤ) ^ rest.length := (by positivity); obtain ⟨hR_lo, hR_hi⟩ := abs_lt.mp hrest_abs
        obtain ⟨hB_lo, hB_hi⟩ := abs_le.mp (by rwa [show (100 : ℤ) = |(100 : ℤ)| by rfl, ← abs_mul] at habs_B)
        rcases modLitDL_evalZ_trichotomy (blockToModDL_valid B) b with hpos1 | hneg1 | hz
        · rw [hpos1]; simp only [one_ne_zero, ↓reduceIte, decide_true, Bool.true_eq_false]
          have hpB99 : 99 * C₀ ≤ 100 * pB := (h1 hpos1).1; rw [pow_succ']
          refine ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, fun _ => by nlinarith, fun h => False.elim h⟩
        · rw [hneg1]; simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte,
            show ((-1 : ℤ) = 1) ↔ False by decide, decide_false, Bool.false_eq_true]
          have hpB99 : 100 * pB ≤ -(99 * C₀) := (hm1 hneg1).1; rw [pow_succ']
          refine ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, fun h => False.elim h, fun _ => by nlinarith⟩
        · simp only [hz, ↓reduceIte]; rw [h0 hz, mul_zero, zero_add]
          exact ⟨by rw [pow_succ']; nlinarith, hrest_t, hrest_f⟩
      · rw [outerBlocksPoly, polyExpr_weight_append, polyExpr_smul_weight, List.length_cons,
          show ((3 : ℤ) ^ (rest.length + 1)).natAbs = 3 ^ (rest.length + 1) by rw [Int.natAbs_pow]; rfl]
        have hstep1 := Nat.mul_le_mul_left (3 ^ (rest.length + 1)) hcor_wt
        have hstep2 : rest.length * 3 ^ rest.length * W_blk ≤ rest.length * 3 ^ (rest.length + 1) * W_blk :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
        exact (Nat.add_le_add hstep1 ih_wt).trans
          ((Nat.add_le_add_left (Nat.add_le_add_left hstep2 _) _).trans_eq (by ring))
  obtain ⟨hp_deg, hp_ev, hp_wt⟩ := houter (chunkList h Lc.rules) hB_len
  have hsign : ∀ b : Fin n → Bool, (L.eval b = true → 1 ≤ PolyExpr.eval (cubeLitDLPTF h L) (boolToBitZ b)) ∧
      (L.eval b = false → PolyExpr.eval (cubeLitDLPTF h L) (boolToBitZ b) ≤ -1) := fun b => by
    have hfl : LitDL.evalRules (chunkList h Lc.rules).flatten Lc.defaultOut b = L.eval b := by
      unfold chunkList; rw [hflat, show LitDL.evalRules Lc.rules Lc.defaultOut b = Lc.eval b from rfl, hLc_eq b]
    exact ⟨fun ht => (hp_ev b).2.1 (hfl.trans ht), fun hf => (hp_ev b).2.2 (hfl.trans hf)⟩
  have halon : PNP.AlonVuAndPodolskiiPTFWeightLB.IsPTF d IsBitVec
      (fun x => L.eval (bitVecToBool x)) (cubeLitDLPTF h L) := by
    refine ⟨hp_deg, fun x hx => ?_⟩
    dsimp only; have hx_eq := (boolToBitZ_bitVecToBool hx).symm; conv_lhs => rw [hx_eq]
    obtain ⟨ht, hf⟩ := hsign (bitVecToBool x); cases hval : L.eval (bitVecToBool x)
    · have := hf hval; exact ⟨fun h0 => by omega, fun h => Bool.noConfusion h⟩
    · have := ht hval; exact ⟨fun _ => rfl, fun _ => by omega⟩
  refine ⟨modDLUnivarDeg_100_le h, hsign, halon, polyExpr_isPTF_to_ks04 L.eval _ halon, ?_⟩
  set S := Nat.sqrt h + 1; set Lg := Nat.log 2 h + 1
  have hS1 : 1 ≤ S := Nat.succ_pos _; have hLg1 : 1 ≤ Lg := Nat.succ_pos _
  have hh_pow : h ≤ 2 ^ Lg := (Nat.lt_pow_succ_log_self (by decide) h).le; obtain ⟨hD, hr⟩ := pp22_eps200_params_le
  obtain ⟨hs6, hcs3⟩ := sqrt_6h_and_ceilSqrt_3h_le h
  have hs_cheb : p1ChebDeg (3 * h) ≤ 4 * S := (by unfold p1ChebDeg; omega)
  have hSLg_pos : 1 ≤ S * Lg := Nat.mul_pos hS1 hLg1
  have hC₀_le : C₀.natAbs ≤ 2 ^ (6000000 * (S * Lg)) := by
    have h1 := pp22ClearConst_le (3 * h) 2 (1 / 200); rw [Nat.max_eq_right (by omega)] at h1
    have hbase : 54 * (3 * h) ≤ 2 ^ (9 * Lg) := by
      have hm1 : 54 * (3 * h) ≤ 256 * 2 ^ Lg := (by have := Nat.mul_le_mul_left 162 hh_pow; omega)
      have hm2 : 256 * 2 ^ Lg = 2 ^ (8 + Lg) := (by rw [pow_add]; ring)
      exact hm1.trans (hm2.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    have hexp : (2 + pp22TaylorDeg 2 (1 / 200)) * p1ChebDeg (3 * h) +
        20 * pp22BernsteinBlocks 2 (1 / 200) * ceilSqrt (3 * h) ≤ 650000 * S := by
      have ha := Nat.mul_le_mul (by omega : 2 + pp22TaylorDeg 2 (1 / 200) ≤ 142) hs_cheb
      have hb := Nat.mul_le_mul (by omega : 20 * pp22BernsteinBlocks 2 (1 / 200) ≤ 212800) hcs3; omega
    refine h1.trans ((Nat.pow_le_pow_left hbase _).trans ((Nat.pow_le_pow_right (by omega) hexp).trans ?_))
    rw [← pow_mul]
    have hmul_le : 9 * Lg * (650000 * S) ≤ 6000000 * (S * Lg) := by
      rw [show 9 * Lg * (650000 * S) = 5850000 * (S * Lg) by ring]; omega
    exact Nat.pow_le_pow_right (by omega) hmul_le
  have hU_wt : polyWeightZ (pp22IntervalClearedZ (3 * h) 2 (1 / 200)) ≤ 2 ^ (10000000 * (S * Lg)) := by
    have hP_wt := (pp22_thm_3_rational_interval_approx (3 * h) 2 (by norm_num : (0 : ℚ) < 1 / 200)
      (by norm_num)).2.2.2.2
    have hexp2 : 7 * (2 + pp22TaylorDeg 2 (1 / 200)) * p1ChebDeg (3 * h) +
        120 * pp22BernsteinBlocks 2 (1 / 200) * ceilSqrt (3 * h) ≤ 4000000 * S := by
      have ha := Nat.mul_le_mul (by omega : 7 * (2 + pp22TaylorDeg 2 (1 / 200)) ≤ 994) hs_cheb
      have hb := Nat.mul_le_mul (by omega : 120 * pp22BernsteinBlocks 2 (1 / 200) ≤ 1276800) hcs3; omega
    have hCeqZ : (C₀.natAbs : ℤ) = C₀ := (by rw [Int.natCast_natAbs, abs_of_pos hC₀_pos])
    have hCeq : (C₀ : ℚ) = (C₀.natAbs : ℚ) := (congrArg (Int.cast : ℤ → ℚ) hCeqZ.symm).trans (Int.cast_natCast _)
    have hq : (polyWeightZ (pp22IntervalClearedZ (3 * h) 2 (1 / 200)) : ℚ) ≤
        (C₀.natAbs : ℚ) * (2 : ℚ) ^ (4000000 * S) := by
      rw [polyWeightZ_pp22IntervalClearedZ_eq, hCeq]
      exact mul_le_mul_of_nonneg_left (hP_wt.trans (pow_le_pow_right₀ (by norm_num) hexp2)) (Nat.cast_nonneg _)
    have hnat : polyWeightZ (pp22IntervalClearedZ (3 * h) 2 (1 / 200)) ≤ C₀.natAbs * 2 ^ (4000000 * S) := by
      exact_mod_cast hq
    refine hnat.trans ((Nat.mul_le_mul_right _ hC₀_le).trans ?_)
    rw [← pow_add]; have hS_le_SLg : S ≤ S * Lg := Nat.le_mul_of_pos_right S hLg1
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hW_blk_le : W_blk ≤ 2 ^ (14000000 * (S * Lg)) := by
    dsimp only [W_blk]
    have h2h : 2 * h ≤ 2 ^ (2 * Lg) :=
      (Nat.mul_le_mul_left 2 hh_pow).trans ((pow_succ' 2 Lg).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    have h6h : max 1 (6 * h) ≤ 2 ^ (4 * Lg) := by
      rw [Nat.max_eq_right (by omega)]
      have hm1 : 6 * h ≤ 8 * 2 ^ Lg := (by have := Nat.mul_le_mul_left 6 hh_pow; omega)
      have hm2 : 8 * 2 ^ Lg = 2 ^ (3 + Lg) := (by rw [pow_add]; ring)
      exact hm1.trans (hm2.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    have hDU : modDLUnivarDeg (3 * h) (1 / 100) ≤ 700000 * S := by
      have := modDLUnivarDeg_100_le h; unfold pp22DegConst at this; omega
    have hpow6 : (max 1 (6 * h)) ^ (modDLUnivarDeg (3 * h) (1 / 100)) ≤ 2 ^ (2800000 * (S * Lg)) := by
      refine (Nat.pow_le_pow_left h6h _).trans ((Nat.pow_le_pow_right (by omega) hDU).trans ?_)
      rw [← pow_mul, show 4 * Lg * (700000 * S) = 2800000 * (S * Lg) by ring]
    refine (Nat.mul_le_mul (Nat.mul_le_mul h2h hU_wt) hpow6).trans ?_
    rw [← pow_add, ← pow_add]; have hLg_le : Lg ≤ S * Lg := Nat.le_mul_of_pos_left Lg hS1
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hm_le : (chunkList h Lc.rules).length ≤ n / h + 1 := by
    unfold chunkList; exact hBs_cnt.trans (Nat.add_le_add_right (Nat.div_le_div_right hLc_len) 1)
  have hm3 : (chunkList h Lc.rules).length * 3 ^ (chunkList h Lc.rules).length ≤ 2 ^ (3 * (n / h + 1)) := by
    set m := (chunkList h Lc.rules).length
    refine (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega : 3 ≤ 2 ^ 2) m)).trans ?_
    rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  refine hp_wt.trans ?_
  set E_big := 3 * (n / h + 1) + 14000000 * (S * Lg)
  have hleft : C₀.natAbs ≤ 2 ^ E_big := hC₀_le.trans (Nat.pow_le_pow_right (by omega) (by dsimp [E_big]; omega))
  have hright : (chunkList h Lc.rules).length * 3 ^ (chunkList h Lc.rules).length * W_blk ≤ 2 ^ E_big :=
    (Nat.mul_le_mul hm3 hW_blk_le).trans_eq (by dsimp [E_big]; rw [← pow_add])
  refine (Nat.add_le_add hleft hright).trans ?_
  rw [← Nat.two_mul, ← pow_succ']; unfold pp22WtConst; exact Nat.pow_le_pow_right (by omega) (by dsimp [E_big]; omega)
end
end PNP.PP22DecisionListPTFUpperCore
